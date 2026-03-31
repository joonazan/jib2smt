use isla_lib::{
    bitvector::{BV, b64::B64},
    ir::*,
    ir_lexer, ir_parser, zencode,
};
use std::collections::{HashMap, HashSet};
use std::env;
use std::fs;
use std::io::{self, BufRead};
use std::time::{Duration, Instant};

mod arm;
mod builtins;
pub mod val;

use val::{
    BigInt, Bv, BvExpr, BvOp, CmpOp, IntExpr, Val, bv_false, sym_bv, sym_int, to_bv, to_int_expr,
};

fn main() {
    let args: Vec<String> = env::args().collect();
    assert!(
        args.len() >= 3,
        "Usage: jib2smt <ir-file> <config.toml> < encodings"
    );

    eprintln!("Loading IR...");
    let (defs, mut symtab, type_info) = load_ir(&args[1]);
    eprintln!("Loading config...");
    let config_defaults = load_config_defaults(&args[2], &symtab);

    let mut functions: HashMap<Name, FnBody> = HashMap::new();
    let mut extern_names: HashMap<Name, String> = HashMap::new();
    let mut let_inits = vec![];
    let mut register_inits = vec![];
    for def in &defs {
        match def {
            Def::Fn(name, params, body) => {
                functions.insert(*name, (params, body));
            }
            Def::Extern(name, _, ext, _, _) => {
                extern_names.insert(*name, ext.clone());
            }
            Def::Let(bindings, init) => {
                let names: Vec<Name> = bindings.iter().map(|(n, _)| *n).collect();
                let_inits.push((names, init));
            }
            Def::Register(name, _, init) => {
                register_inits.push((*name, init));
            }
            _ => {}
        }
    }

    let mut env = config_defaults;
    env.insert(HAVE_EXCEPTION, Val::Bits(bv_false()));
    env.insert(CURRENT_EXCEPTION, Val::Unit);

    // Pre-populate all declared registers with zero defaults so that Ref(&reg)
    // works during let/register initializers. Config and init bodies override these.
    for def in &defs {
        if let Def::Register(name, _, _) = def
            && !env.contains_key(name)
        {
            env.insert(*name, Val::Bits(Bv::zeros(64)));
        }
    }

    // Build register families for interception
    let mut reg_families = Vec::new();
    let mut read_fns = HashMap::new();
    let mut set_fns = HashMap::new();
    let mut all_output_names = HashSet::new();

    for (prefix, read, set, width, count) in arm::reg_families() {
        let idx = reg_families.len();
        let read_name = symtab.lookup(&zencode::encode(read));
        read_fns.insert(read_name, idx);
        if let Some(s) = set {
            let n = symtab.lookup(&zencode::encode(s));
            set_fns.insert(n, idx);
        }
        let output_names: Vec<Name> = if count == 1 {
            let s: &'static str = Box::leak(format!("zoutput_{}", prefix).into_boxed_str());
            vec![symtab.intern(s)]
        } else {
            (0..count)
                .map(|i| {
                    let s: &'static str =
                        Box::leak(format!("zoutput_{}{}", prefix, i).into_boxed_str());
                    symtab.intern(s)
                })
                .collect()
        };
        for n in &output_names {
            all_output_names.insert(*n);
        }
        reg_families.push(RegFamily {
            prefix,
            width,
            count,
            output_names,
        });
    }

    let mut ctx = Ctx {
        symtab: &symtab,
        functions,
        extern_names,
        type_info: &type_info,
        reg_families,
        read_fns,
        set_fns,
        all_output_names,
        deadline: Instant::now(), // placeholder, set per-instruction
    };

    // env is globals (registers, config defaults, etc.)
    let mut globals = env;

    // Run top-level let bindings (they define constants used by register initializers).
    // Pre-insert the names as globals so assign() writes them to the global store.
    eprintln!("Running let initializers...");
    for (names, init_body) in &let_inits {
        for name in names {
            globals.insert(*name, Val::Unit);
        }
        globals = run_concrete(init_body, globals, &ctx);
    }

    // Run register initializers for registers not already set by config
    eprintln!("Running register initializers...");
    for (name, init_body) in &register_inits {
        if globals.contains_key(name) {
            continue;
        }
        globals.insert(*name, Val::Unit);
        globals = run_concrete(init_body, globals, &ctx);
    }

    eprintln!("Initializing ARM registers...");
    arm::init_registers(&mut globals, &symtab, &ctx);

    let execute_fn = symtab.lookup(&zencode::encode(arm::execute_fn()));

    for line in io::stdin().lock().lines() {
        let line = line.expect("failed to read stdin");
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let (instr_name, enc_str) = line
            .split_once('\t')
            .expect("expected tab-separated instruction name and encoding");
        let opcode = parse_encoding(enc_str);
        ctx.deadline = Instant::now() + Duration::from_secs(10);

        let (params, decode_body) = ctx.functions.get(&execute_fn).unwrap();
        let decode_args = arm::execute_args(opcode);
        let mut locals = Env::new();
        for (param, val) in params.iter().zip(decode_args) {
            locals.insert(*param, val);
        }
        let tree = execute(decode_body, 0, locals, globals.clone(), Vec::new(), &ctx);

        if timed_out(&tree) {
            eprintln!("TIMEOUT: {}\t{}", instr_name, enc_str);
        } else {
            //eprintln!("{}: {} path(s)", instr_name, count_leaves(&tree));
        }

        //print_tree(&tree, &ctx);
    }
}

/// Output map: only the register values we care about.
type Outputs = HashMap<Name, Val>;

pub enum ExecTree {
    Leaf(Outputs),
    /// Condition is a width-1 BvExpr.
    Branch(BvExpr, Box<ExecTree>, Box<ExecTree>),
    TimedOut,
}

type Env = im::HashMap<Name, Val>;

#[allow(dead_code)]
fn print_tree(tree: &ExecTree, ctx: &Ctx) {
    match tree {
        ExecTree::Leaf(env) => {
            let mut found = false;
            for fam in &ctx.reg_families {
                for (i, out_name) in fam.output_names.iter().enumerate() {
                    if let Some(v) = env.get(out_name) {
                        if fam.count == 1 {
                            println!("{} = {:?}", fam.prefix, v);
                        } else {
                            println!("{}{} = {:?}", fam.prefix, i, v);
                        }
                        found = true;
                    }
                }
            }
            if !found {
                eprintln!("(leaf with no register outputs)");
            }
        }
        ExecTree::Branch(cond, then_tree, else_tree) => {
            println!("if {:?} {{", cond);
            print_tree(then_tree, ctx);
            println!("}} else {{");
            print_tree(else_tree, ctx);
            println!("}}");
        }
        ExecTree::TimedOut => {
            println!("(timed out)");
        }
    }
}

struct RegFamily {
    prefix: &'static str,
    width: RegWidth,
    count: u32,
    output_names: Vec<Name>,
}

#[derive(Clone)]
enum RegWidth {
    Dynamic,
    Fixed(u32),
}

struct Ctx<'ir> {
    symtab: &'ir Symtab<'ir>,
    functions: HashMap<Name, FnBody<'ir>>,
    extern_names: HashMap<Name, String>,
    type_info: &'ir IRTypeInfo,
    reg_families: Vec<RegFamily>,
    read_fns: HashMap<Name, usize>,
    set_fns: HashMap<Name, usize>,
    all_output_names: HashSet<Name>,
    deadline: Instant,
}

type FnBody<'a> = (&'a [Name], &'a [Instr<Name, B64>]);

impl<'ir> Ctx<'ir> {
    fn decode_name(&self, n: Name) -> String {
        zencode::decode(self.symtab.to_str(n))
    }
}

fn default_val(ty: &Ty<Name>, type_info: &IRTypeInfo) -> Val {
    match ty {
        Ty::Unit => Val::Unit,
        Ty::Bool | Ty::Bit => Val::Bits(Bv::zeros(1)),
        Ty::Bits(n) => Val::Bits(Bv::zeros(*n)),
        Ty::I64 | Ty::I128 => Val::Int(BigInt::from(0)),
        Ty::Enum(id) => Val::Enum(*id),
        Ty::Struct(id) => {
            let fields = type_info.structs.get(id).unwrap();
            Val::Struct(
                fields
                    .iter()
                    .map(|(k, ty)| (*k, default_val(ty, type_info)))
                    .collect(),
            )
        }
        Ty::List(_) => Val::List(vec![]),
        Ty::Vector(inner) => Val::Vec(vec![default_val(inner, type_info)]),
        Ty::FixedVector(n, inner) => Val::Vec(vec![default_val(inner, type_info); *n as usize]),
        _ => Val::Unit,
    }
}

fn load_ir<'a>(path: &str) -> (Vec<Def<Name, B64>>, Symtab<'a>, IRTypeInfo) {
    let src = fs::read_to_string(path).unwrap();
    let src: &'static str = Box::leak(src.into_boxed_str());
    let mut symtab = Symtab::new();
    let defs = ir_parser::IrParser::new()
        .parse(&mut symtab, ir_lexer::new_ir_lexer(src))
        .unwrap_or_else(|e| panic!("Parse error: {}", e));
    let type_info = IRTypeInfo::new(&defs);
    (defs, symtab, type_info)
}

fn load_config_defaults(path: &str, symtab: &Symtab) -> Env {
    let src = fs::read_to_string(path).unwrap();
    let table: toml::Table = src.parse().unwrap();
    let mut defaults = Env::new();

    let defs = table
        .get("registers")
        .and_then(|v| v.as_table())
        .and_then(|r| r.get("defaults"))
        .and_then(|v| v.as_table());

    if let Some(defs) = defs {
        for (key, val) in defs {
            let name = symtab.lookup(&zencode::encode(key));
            defaults.insert(name, toml_to_val(val));
        }
    }
    defaults
}

fn toml_to_val(val: &toml::Value) -> Val {
    match val {
        toml::Value::Boolean(b) => Val::Bits(Bv::from_bool(*b)),
        toml::Value::Integer(n) => Val::Int(BigInt::from(*n)),
        toml::Value::String(s) => {
            let s = s.trim();
            if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
                let width = (hex.len() * 4) as u32;
                Val::Bits(Bv::from_u64(u64::from_str_radix(hex, 16).unwrap(), width))
            } else if let Some(bin) = s.strip_prefix("0b") {
                let width = bin.len() as u32;
                Val::Bits(Bv::from_u64(u64::from_str_radix(bin, 2).unwrap(), width))
            } else if s.starts_with('{') {
                let inner = s.trim_start_matches('{').trim_end_matches('}').trim();
                if let Some((_, v)) = inner.split_once('=') {
                    toml_to_val(&toml::Value::String(v.trim().to_string()))
                } else {
                    Val::String(s.to_string())
                }
            } else {
                Val::String(s.to_string())
            }
        }
        _ => Val::String(format!("{}", val)),
    }
}

/// Parse "1 1 0 0 1 1 1 0 1 0 0 Rm:5 imm6:6 Rn:5 Rd:5" into an opcode Val.
/// Register fields (R-prefix) get distinct concrete indices (0, 1, 2, ...).
/// Immediate fields (imm/simm prefix) and anonymous fields (_) get concrete 0.
/// All other named fields (Q, size, sz, opc, ...) become symbolic BvExpr::Var.
/// The result is Val::Bits if fully concrete, Val::SymBv if any symbolic field is present.
fn parse_encoding(enc: &str) -> Val {
    let mut parts: Vec<BvExpr> = Vec::new();
    let mut reg_map: HashMap<&str, u32> = HashMap::new();
    let mut next_reg = 0u32;

    for t in enc.split_whitespace() {
        if t == "0" {
            parts.push(BvExpr::Lit(Bv::zeros(1)));
        } else if t == "1" {
            parts.push(BvExpr::Lit(Bv::from_u64(1, 1)));
        } else if let Some(c) = t.find(':') {
            let name = &t[..c];
            let w: u32 = t[c + 1..].parse().unwrap_or(1);
            if name.starts_with('R') {
                let val = *reg_map.entry(name).or_insert_with(|| {
                    let r = next_reg;
                    next_reg += 1;
                    r
                });
                parts.push(BvExpr::Lit(Bv::from_u64(val as u64 & ((1u64 << w) - 1), w)));
            } else if name.starts_with("imm") || name.starts_with("simm") || name.starts_with('_') {
                parts.push(BvExpr::Lit(Bv::zeros(w)));
            } else {
                parts.push(BvExpr::Var(name.to_string(), w));
            }
        }
    }

    assert!(!parts.is_empty(), "empty encoding");
    parts.reverse();
    sym_bv(BvExpr::concat(parts))
}

#[derive(Clone)]
struct Frame<'ir> {
    body: &'ir [Instr<Name, B64>],
    pc: usize,
    return_loc: Loc<Name>,
    saved_locals: Env,
}

/// Run a body to completion with no symbolic branching. Returns globals.
/// Used for concrete initialization (let bindings, register inits, InitFeatureImpl).
fn run_concrete<'ir>(
    initial_body: &'ir [Instr<Name, B64>],
    mut globals: Env,
    ctx: &Ctx<'ir>,
) -> Env {
    let mut body = initial_body;
    let mut pc = 0;
    let mut locals = Env::new();
    let mut stack: Vec<Frame> = Vec::new();
    loop {
        if pc >= body.len() {
            if let Some(frame) = stack.pop() {
                let ret = locals.get(&RETURN).cloned().unwrap_or(Val::Unit);
                locals = frame.saved_locals;
                assign(&frame.return_loc, ret, &mut locals, &mut globals);
                body = frame.body;
                pc = frame.pc;
                continue;
            }
            return globals;
        }
        match &body[pc] {
            Instr::Decl(id, ty, _) => {
                locals.insert(*id, default_val(ty, ctx.type_info));
                pc += 1;
            }
            Instr::Init(id, _, exp, _) => {
                let v = eval_exp(exp, &locals, &globals, ctx);
                locals.insert(*id, v);
                pc += 1;
            }
            Instr::Copy(loc, exp, _) => {
                let v = eval_exp(exp, &locals, &globals, ctx);
                assign(loc, v, &mut locals, &mut globals);
                pc += 1;
            }
            Instr::Jump(cond, target, _) => {
                match eval_exp(cond, &locals, &globals, ctx).is_true() {
                    Some(true) => pc = *target,
                    Some(false) => pc += 1,
                    _ => panic!("symbolic branch in concrete execution"),
                }
            }
            Instr::Goto(target) => pc = *target,
            Instr::Call(loc, _, name, args, _) => {
                let arg_vals: Vec<Val> = args
                    .iter()
                    .map(|a| eval_exp(a, &locals, &globals, ctx))
                    .collect();
                if let Some(ret) = try_builtin(*name, &arg_vals, &mut globals, ctx) {
                    assign(loc, ret, &mut locals, &mut globals);
                    pc += 1;
                } else {
                    let (params, callee_body) = ctx.functions.get(name).unwrap();
                    stack.push(Frame {
                        body,
                        pc: pc + 1,
                        return_loc: loc.clone(),
                        saved_locals: locals,
                    });
                    locals = Env::new();
                    for (param, val) in params.iter().zip(arg_vals) {
                        locals.insert(*param, val);
                    }
                    body = callee_body;
                    pc = 0;
                }
            }
            Instr::End | Instr::Arbitrary | Instr::Exit(_, _) => {
                if let Some(frame) = stack.pop() {
                    let ret = locals.get(&RETURN).cloned().unwrap_or(Val::Unit);
                    locals = frame.saved_locals;
                    assign(&frame.return_loc, ret, &mut locals, &mut globals);
                    body = frame.body;
                    pc = frame.pc;
                } else {
                    return globals;
                }
            }
            instr => panic!("unhandled instruction: {:?}", instr),
        }
    }
}

fn extract_outputs(env: &Env, ctx: &Ctx) -> Outputs {
    let mut out = Outputs::new();
    for name in &ctx.all_output_names {
        if let Some(v) = env.get(name) {
            out.insert(*name, v.clone());
        }
    }
    out
}

/// Call a builtin or intercepted function. Returns Some(return_value) if handled,
/// None if it's a regular IR function that needs to be entered via the call stack.
fn try_builtin(fn_name: Name, arg_vals: &[Val], env: &mut Env, ctx: &Ctx) -> Option<Val> {
    // isla-lib internal primitives
    if let Some(r) = builtins::eval_internal(fn_name, arg_vals.to_vec()) {
        return Some(r);
    }
    // Register reads
    if let Some(&fam_idx) = ctx.read_fns.get(&fn_name) {
        let fam = &ctx.reg_families[fam_idx];
        let val = if fam.count == 1 {
            let width = match fam.width {
                RegWidth::Fixed(w) => w,
                RegWidth::Dynamic => panic!("{}_read: unindexed but dynamic width?", fam.prefix),
            };
            Val::SymBv(BvExpr::Var(fam.prefix.to_string(), width))
        } else {
            let n = arg_vals[0]
                .as_int()
                .map(|n| n.to_u32_wrapping())
                .expect("symbolic register index in read");
            let width = match fam.width {
                RegWidth::Dynamic => arg_vals[1]
                    .as_int()
                    .map(|n| n.to_u32_wrapping())
                    .expect("symbolic register width in read"),
                RegWidth::Fixed(w) => w,
            };
            Val::SymBv(BvExpr::Var(format!("{}{}", fam.prefix, n), width))
        };
        return Some(val);
    }
    // Register writes
    if let Some(&fam_idx) = ctx.set_fns.get(&fn_name) {
        let fam = &ctx.reg_families[fam_idx];
        if fam.count == 1 {
            env.insert(fam.output_names[0], arg_vals[0].clone());
        } else {
            let n = arg_vals[0]
                .as_int()
                .map(|n| n.to_u32_wrapping() as usize)
                .expect("symbolic register index in write");
            let val_idx = match fam.width {
                RegWidth::Dynamic => 2,
                RegWidth::Fixed(_) => 1,
            };
            env.insert(fam.output_names[n], arg_vals[val_idx].clone());
        }
        return Some(Val::Unit);
    }
    // Extern builtins — only if there is no IR function body for this name
    if let Some(ext) = ctx.extern_names.get(&fn_name) && !ctx.functions.contains_key(&fn_name) {
        let r = builtins::eval_builtin(ext, arg_vals.to_vec())
            .unwrap_or_else(|| panic!("builtin '{}' returned None (unimplemented)", ext));
        return Some(r);
    }
    // Union constructors
    if ctx.type_info.union_ctors.contains(&fn_name) {
        let val = if arg_vals.is_empty() {
            Val::Unit
        } else {
            arg_vals[0].clone()
        };
        return Some(Val::Ctor(fn_name, Box::new(val)));
    }
    None
}

fn execute<'ir>(
    mut body: &'ir [Instr<Name, B64>],
    mut pc: usize,
    mut locals: Env,
    mut globals: Env,
    mut stack: Vec<Frame<'ir>>,
    ctx: &Ctx<'ir>,
) -> ExecTree {
    loop {
        if pc >= body.len() {
            if let Some(frame) = stack.pop() {
                let ret = locals.get(&RETURN).cloned().unwrap_or(Val::Unit);
                locals = frame.saved_locals;
                assign(&frame.return_loc, ret, &mut locals, &mut globals);
                body = frame.body;
                pc = frame.pc;
                continue;
            }
            return ExecTree::Leaf(extract_outputs(&globals, ctx));
        }
        match &body[pc] {
            Instr::Decl(id, ty, _) => {
                locals.insert(*id, default_val(ty, ctx.type_info));
                pc += 1;
            }
            Instr::Init(id, _, exp, _) => {
                let v = eval_exp(exp, &locals, &globals, ctx);
                locals.insert(*id, v);
                pc += 1;
            }
            Instr::Copy(loc, exp, _) => {
                let v = eval_exp(exp, &locals, &globals, ctx);
                assign(loc, v, &mut locals, &mut globals);
                pc += 1;
            }
            Instr::Jump(cond, target, _) => {
                let cond_val = eval_exp(cond, &locals, &globals, ctx);
                match cond_val.is_true() {
                    Some(true) => pc = *target,
                    Some(false) => pc += 1,
                    None => {
                        if Instant::now() > ctx.deadline {
                            return ExecTree::TimedOut;
                        }
                        let cond_expr = to_bv(cond_val.clone()).unwrap_or_else(|| {
                            panic!("non-bitvector branch in {:?}: {:?}", body[pc], cond_val)
                        });
                        eprintln!("  branch on: {:?}", cond_expr);
                        let then_tree = execute(
                            body,
                            *target,
                            locals.clone(),
                            globals.clone(),
                            stack.clone(),
                            ctx,
                        );
                        let else_tree = execute(body, pc + 1, locals, globals, stack, ctx);
                        return ExecTree::Branch(
                            cond_expr,
                            Box::new(then_tree),
                            Box::new(else_tree),
                        );
                    }
                }
            }
            Instr::Goto(target) => pc = *target,
            Instr::Call(loc, _, name, args, _) => {
                let arg_vals: Vec<Val> = args
                    .iter()
                    .map(|a| eval_exp(a, &locals, &globals, ctx))
                    .collect();
                if let Some(ret) = try_builtin(*name, &arg_vals, &mut globals, ctx) {
                    assign(loc, ret, &mut locals, &mut globals);
                    pc += 1;
                } else {
                    let (params, callee_body) = ctx
                        .functions
                        .get(name)
                        .unwrap_or_else(|| panic!("unknown function: {}", ctx.decode_name(*name)));
                    stack.push(Frame {
                        body,
                        pc: pc + 1,
                        return_loc: loc.clone(),
                        saved_locals: locals,
                    });
                    // Fresh locals with just the params
                    locals = Env::new();
                    for (param, val) in params.iter().zip(arg_vals) {
                        locals.insert(*param, val);
                    }
                    body = callee_body;
                    pc = 0;
                }
            }
            Instr::End | Instr::Arbitrary | Instr::Exit(_, _) => {
                if let Some(frame) = stack.pop() {
                    let ret = locals.get(&RETURN).cloned().unwrap_or(Val::Unit);
                    locals = frame.saved_locals;
                    assign(&frame.return_loc, ret, &mut locals, &mut globals);
                    body = frame.body;
                    pc = frame.pc;
                } else {
                    return ExecTree::Leaf(extract_outputs(&globals, ctx));
                }
            }
            instr => panic!("unhandled instruction: {:?}", instr),
        }
    }
}

fn assign(loc: &Loc<Name>, val: Val, locals: &mut Env, globals: &mut Env) {
    match loc {
        Loc::Id(id) => {
            if globals.contains_key(id) {
                globals.insert(*id, val);
            } else {
                locals.insert(*id, val);
            }
        }
        Loc::Field(inner, field) => {
            let base_id = inner.id();
            let store = if globals.contains_key(&base_id) {
                &mut *globals
            } else {
                &mut *locals
            };
            let mut base = store
                .get(&base_id)
                .cloned()
                .unwrap_or(Val::Struct(HashMap::new()));
            if let Val::Struct(ref mut fields) = base {
                fields.insert(*field, val);
            }
            store.insert(base_id, base);
        }
        Loc::Addr(inner) => {
            let id = inner.id();
            if globals.contains_key(&id) {
                globals.insert(id, val);
            } else {
                locals.insert(id, val);
            }
        }
    }
}

fn eval_exp(exp: &Exp<Name>, locals: &Env, globals: &Env, ctx: &Ctx) -> Val {
    let lookup = |id: &Name| locals.get(id).or_else(|| globals.get(id)).cloned();
    match exp {
        Exp::Id(id) => {
            if let Some(v) = lookup(id) {
                v
            } else if ctx.type_info.enum_members.contains_key(id) {
                Val::Enum(*id)
            } else {
                panic!("unbound variable: {}", ctx.decode_name(*id))
            }
        }
        Exp::Bool(b) => Val::Bits(Bv::from_bool(*b)),
        Exp::Bits(bv) => Val::Bits(Bv::from_u64(bv.lower_u64(), bv.len())),
        Exp::I64(n) => Val::Int(BigInt::from(*n)),
        Exp::I128(n) => Val::Int(BigInt::from(*n)),
        Exp::Unit => Val::Unit,
        Exp::String(s) => Val::String(s.clone()),
        Exp::Ref(id) => {
            lookup(id).unwrap_or_else(|| panic!("unbound register ref: {}", ctx.decode_name(*id)))
        }
        Exp::Struct(_, fields) => {
            let map = fields
                .iter()
                .map(|(n, e)| (*n, eval_exp(e, locals, globals, ctx)))
                .collect();
            Val::Struct(map)
        }
        Exp::Field(exp, field) => {
            let val = eval_exp(exp, locals, globals, ctx);
            match val {
                Val::Struct(ref fields) => fields
                    .get(field)
                    .cloned()
                    .unwrap_or_else(|| panic!("struct has no field {}", ctx.decode_name(*field))),
                // Some Sail registers pack struct fields into a bitvector.
                // Field access on a bitvector returns the bitvector itself;
                // the caller extracts the relevant bits via slicing.
                Val::Bits(_) | Val::SymBv(_) => val,
                _ => panic!("field access on non-struct: {:?}", val),
            }
        }
        Exp::Kind(variant, exp) => {
            let val = eval_exp(exp, locals, globals, ctx);
            // Isla's Kind returns true when the ctor does NOT match (used as jump-to-else).
            let is_mismatch = !matches!(&val, Val::Ctor(v, _) if v == variant);
            Val::Bits(Bv::from_bool(is_mismatch))
        }
        Exp::Unwrap(variant, exp) => {
            let val = eval_exp(exp, locals, globals, ctx);
            match val {
                Val::Ctor(v, inner) if v == *variant => *inner,
                Val::Ctor(v, _) => panic!(
                    "unwrap {} on {}",
                    ctx.decode_name(*variant),
                    ctx.decode_name(v)
                ),
                ref v => panic!("unwrap {} on {:?}", ctx.decode_name(*variant), v),
            }
        }
        Exp::Call(op, args) => {
            let vals: Vec<Val> = args
                .iter()
                .map(|a| eval_exp(a, locals, globals, ctx))
                .collect();
            eval_op(*op, vals)
        }
        Exp::Undefined(ty) => panic!(
            "hit Exp::Undefined({:?}): the spec says this value is unspecified",
            ty
        ),
    }
}

fn eval_op(op: Op, mut args: Vec<Val>) -> Val {
    macro_rules! arg1 {
        () => {
            args.remove(0)
        };
    }
    macro_rules! arg2 {
        () => {{
            let a = args.remove(0);
            let b = args.remove(0);
            (a, b)
        }};
    }

    // Helper: boolean result from concrete comparison
    let bool_val = |b: bool| -> Val { Val::Bits(Bv::from_bool(b)) };

    match op {
        Op::Not => {
            let a = arg1!();
            match a {
                Val::Bits(bv) => Val::Bits(bv.not()),
                Val::SymBv(e) => sym_bv(BvExpr::op(BvOp::Not, vec![e])),
                v => panic!("Op::Not on non-bitvector: {:?}", v),
            }
        }
        Op::And => {
            let (a, b) = arg2!();
            match (a, b) {
                (Val::Bits(x), Val::Bits(y)) => Val::Bits(x.and(&y)),
                (a, b) => sym_bv_binop(BvOp::And, a, b),
            }
        }
        Op::Or => {
            let (a, b) = arg2!();
            match (a, b) {
                (Val::Bits(x), Val::Bits(y)) => Val::Bits(x.or(&y)),
                (a, b) => sym_bv_binop(BvOp::Or, a, b),
            }
        }
        Op::Eq => {
            let (a, b) = arg2!();
            match (&a, &b) {
                (Val::Bits(x), Val::Bits(y)) => bool_val(x == y),
                (Val::Int(x), Val::Int(y)) => bool_val(x == y),
                (Val::Enum(x), Val::Enum(y)) => bool_val(x == y),
                _ => match (to_bv(a.clone()), to_bv(b.clone())) {
                    (Some(ea), Some(eb)) => sym_bv(BvExpr::cmp(CmpOp::Eq, ea, eb)),
                    _ => match (to_int_expr(a.clone()), to_int_expr(b.clone())) {
                        (Some(ea), Some(eb)) => sym_bv(BvExpr::int_cmp(CmpOp::Eq, ea, eb)),
                        _ => panic!("Op::Eq on incompatible values: {:?} {:?}", a, b),
                    },
                },
            }
        }
        Op::Neq => {
            let (a, b) = arg2!();
            match (&a, &b) {
                (Val::Bits(x), Val::Bits(y)) => bool_val(x != y),
                (Val::Int(x), Val::Int(y)) => bool_val(x != y),
                (Val::Enum(x), Val::Enum(y)) => bool_val(x != y),
                _ => match (to_bv(a.clone()), to_bv(b.clone())) {
                    (Some(ea), Some(eb)) => sym_bv(BvExpr::cmp(CmpOp::Neq, ea, eb)),
                    _ => match (to_int_expr(a.clone()), to_int_expr(b.clone())) {
                        (Some(ea), Some(eb)) => sym_bv(BvExpr::int_cmp(CmpOp::Neq, ea, eb)),
                        _ => panic!("Op::Neq on incompatible values: {:?} {:?}", a, b),
                    },
                },
            }
        }
        Op::Lt => {
            let (a, b) = arg2!();
            match (&a, &b) {
                (Val::Int(x), Val::Int(y)) => bool_val(x < y),
                _ => match (to_int_expr(a.clone()), to_int_expr(b.clone())) {
                    (Some(ea), Some(eb)) => sym_bv(BvExpr::int_cmp(CmpOp::IntLt, ea, eb)),
                    _ => panic!("Op::Lt on non-integer values: {:?} {:?}", a, b),
                },
            }
        }
        Op::Gt => {
            let (a, b) = arg2!();
            match (&a, &b) {
                (Val::Int(x), Val::Int(y)) => bool_val(x > y),
                _ => match (to_int_expr(a.clone()), to_int_expr(b.clone())) {
                    (Some(ea), Some(eb)) => sym_bv(BvExpr::int_cmp(CmpOp::IntGt, ea, eb)),
                    _ => panic!("Op::Gt on non-integer values: {:?} {:?}", a, b),
                },
            }
        }
        Op::Lteq => {
            let (a, b) = arg2!();
            match (&a, &b) {
                (Val::Int(x), Val::Int(y)) => bool_val(x <= y),
                _ => match (to_int_expr(a.clone()), to_int_expr(b.clone())) {
                    (Some(ea), Some(eb)) => sym_bv(BvExpr::int_cmp(CmpOp::IntLteq, ea, eb)),
                    _ => panic!("Op::Lteq on non-integer values: {:?} {:?}", a, b),
                },
            }
        }
        Op::Gteq => {
            let (a, b) = arg2!();
            match (&a, &b) {
                (Val::Int(x), Val::Int(y)) => bool_val(x >= y),
                _ => match (to_int_expr(a.clone()), to_int_expr(b.clone())) {
                    (Some(ea), Some(eb)) => sym_bv(BvExpr::int_cmp(CmpOp::IntGteq, ea, eb)),
                    _ => panic!("Op::Gteq on non-integer values: {:?} {:?}", a, b),
                },
            }
        }
        Op::Add => {
            let (a, b) = arg2!();
            match (a, b) {
                (Val::Int(x), Val::Int(y)) => Val::Int(x + y),
                (a, b) => match (to_int_expr(a.clone()), to_int_expr(b.clone())) {
                    (Some(ea), Some(eb)) => sym_int(ea + eb),
                    _ => panic!("Op::Add on non-integer values: {:?} {:?}", a, b),
                },
            }
        }
        Op::Sub => {
            let (a, b) = arg2!();
            match (a, b) {
                (Val::Int(x), Val::Int(y)) => Val::Int(x - y),
                (a, b) => match (to_int_expr(a.clone()), to_int_expr(b.clone())) {
                    (Some(ea), Some(eb)) => sym_int(ea - eb),
                    _ => panic!("Op::Sub on non-integer values: {:?} {:?}", a, b),
                },
            }
        }
        Op::Bvnot => {
            let a = arg1!();
            match a {
                Val::Bits(bv) => Val::Bits(bv.not()),
                Val::SymBv(e) => sym_bv(BvExpr::op(BvOp::Not, vec![e])),
                a => panic!("Op::Bvnot on non-bitvector: {:?}", a),
            }
        }
        Op::Bvor => {
            let (a, b) = arg2!();
            match (a, b) {
                (Val::Bits(x), Val::Bits(y)) => Val::Bits(x.or(&y)),
                (a, b) => sym_bv_binop(BvOp::Or, a, b),
            }
        }
        Op::Bvxor => {
            let (a, b) = arg2!();
            match (a, b) {
                (Val::Bits(x), Val::Bits(y)) => Val::Bits(x.xor(&y)),
                (a, b) => sym_bv_binop(BvOp::Xor, a, b),
            }
        }
        Op::Bvand => {
            let (a, b) = arg2!();
            match (a, b) {
                (Val::Bits(x), Val::Bits(y)) => Val::Bits(x.and(&y)),
                (a, b) => sym_bv_binop(BvOp::And, a, b),
            }
        }
        Op::Bvadd => {
            let (a, b) = arg2!();
            match (a, b) {
                (Val::Bits(x), Val::Bits(y)) => Val::Bits(x.add(&y)),
                (a, b) => sym_bv_binop(BvOp::Add, a, b),
            }
        }
        Op::Bvsub => {
            let (a, b) = arg2!();
            match (a, b) {
                (Val::Bits(x), Val::Bits(y)) => Val::Bits(x.sub(&y)),
                (a, b) => sym_bv_binop(BvOp::Sub, a, b),
            }
        }
        Op::Slice(width) => {
            let bv = arg1!();
            let start = if !args.is_empty() {
                arg1!()
            } else {
                Val::Int(BigInt::new())
            };
            let s = start
                .as_int()
                .map(|n| n.to_u32_wrapping())
                .expect("symbolic slice start");
            match bv {
                Val::Bits(b) => Val::Bits(b.slice(s, width)),
                Val::SymBv(e) => sym_bv(BvExpr::extract(s..s + width, e)),
                v => panic!("Op::Slice on non-bitvector: {:?}", v),
            }
        }
        Op::ZeroExtend(width) => {
            let a = arg1!();
            match a {
                Val::Bits(bv) => Val::Bits(bv.zero_extend(width)),
                Val::SymBv(e) => {
                    let old = e.width();
                    if width > old {
                        let zeros = BvExpr::Lit(Bv::zeros(width - old));
                        sym_bv(BvExpr::concat(vec![e, zeros]))
                    } else {
                        sym_bv(e)
                    }
                }
                a => panic!("Op::ZeroExtend on non-bitvector: {:?}", a),
            }
        }
        Op::Signed(_) => {
            let a = arg1!();
            match a {
                Val::Bits(bv) => Val::Int(bv.signed()),
                Val::SymBv(e) => sym_int(IntExpr::bv2int(e)),
                a => panic!("Op::Signed on non-bitvector: {:?}", a),
            }
        }
        Op::Unsigned(_) => {
            let a = arg1!();
            match a {
                Val::Bits(bv) => Val::Int(bv.unsigned()),
                Val::SymBv(e) => sym_int(IntExpr::bv2nat(e)),
                a => panic!("Op::Unsigned on non-bitvector: {:?}", a),
            }
        }
        Op::Concat => {
            let (a, b) = arg2!();
            match (a, b) {
                (Val::Bits(x), Val::Bits(y)) => Val::Bits(x.append(&y)),
                (a, b) => sym_bv(BvExpr::concat(vec![to_bv(b).unwrap(), to_bv(a).unwrap()])),
            }
        }
        Op::Bvaccess => {
            let (a, b) = arg2!();
            match (a.as_bits(), b.as_int()) {
                (Some(bv), Some(idx)) => Val::Bits(Bv::from_bool(bv.bit(idx.to_u32_wrapping()))),
                _ => panic!("Op::Bvaccess on non-bitvector or non-integer"),
            }
        }
        Op::SetSlice => panic!("Op::SetSlice not implemented"),
        Op::Head | Op::Tail | Op::IsEmpty => panic!("list ops not supported"),
    }
}

fn sym_bv_binop(op: BvOp, a: Val, b: Val) -> Val {
    match (to_bv(a.clone()), to_bv(b.clone())) {
        (Some(ea), Some(eb)) => sym_bv(BvExpr::op(op, vec![ea, eb])),
        _ => panic!(
            "sym_bv_binop {:?}: non-bitvector operands: {:?} {:?}",
            op, a, b
        ),
    }
}

fn count_leaves(tree: &ExecTree) -> usize {
    match tree {
        ExecTree::Leaf(_) => 1,
        ExecTree::Branch(_, t, e) => count_leaves(t) + count_leaves(e),
        ExecTree::TimedOut => 0,
    }
}

fn timed_out(tree: &ExecTree) -> bool {
    match tree {
        ExecTree::Leaf(_) => false,
        ExecTree::Branch(_, t, e) => timed_out(t) || timed_out(e),
        ExecTree::TimedOut => true,
    }
}
