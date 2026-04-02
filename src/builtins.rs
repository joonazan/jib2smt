// Mapping from Sail builtin extern names to implementations.

use crate::val::*;
use std::rc::Rc;
use std::sync::LazyLock;

/// Sail uses 2^1000000 as a sentinel for infinity in FP specs.
static REAL_INFINITY: LazyLock<Rational> =
    LazyLock::new(|| Rational::from(BigInt::from(1) << 1_000_000));

fn bool_val(b: bool) -> Val {
    Val::Bits(Bv::from_bool(b))
}
fn int_val(n: impl Into<BigInt>) -> Val {
    Val::Int(n.into())
}

pub fn eval_builtin(name: &str, mut args: Vec<Val>) -> Option<Val> {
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

    match name {
        "eq_bool" => {
            let (a, b) = arg2!();
            match (to_bv(a), to_bv(b)) {
                (Some(ea), Some(eb)) => Some(sym_bv(BvExpr::cmp(CmpOp::Eq, ea, eb))),
                _ => None,
            }
        }
        "not" => {
            let a = arg1!();
            match a {
                Val::Bits(bv) => Some(Val::Bits(bv.not())),
                Val::SymBv(e) => Some(sym_bv(BvExpr::op(BvOp::Not, vec![e]))),
                v => panic!("not: unexpected arg: {:?}", v),
            }
        }
        "and_bool" => {
            let (a, b) = arg2!();
            match (to_bv(a), to_bv(b)) {
                (Some(ea), Some(eb)) => Some(sym_bv(BvExpr::op(BvOp::And, vec![ea, eb]))),
                _ => None,
            }
        }
        "or_bool" => {
            let (a, b) = arg2!();
            match (to_bv(a), to_bv(b)) {
                (Some(ea), Some(eb)) => Some(sym_bv(BvExpr::op(BvOp::Or, vec![ea, eb]))),
                _ => None,
            }
        }

        "eq_int" => {
            let (a, b) = arg2!();
            int_cmp_or_sym(a, b, |x, y| x == y, CmpOp::Eq)
        }
        "lt" => {
            let (a, b) = arg2!();
            int_cmp_or_sym(a, b, |x, y| x < y, CmpOp::IntLt)
        }
        "gt" => {
            let (a, b) = arg2!();
            int_cmp_or_sym(a, b, |x, y| x > y, CmpOp::IntGt)
        }
        "lteq" => {
            let (a, b) = arg2!();
            int_cmp_or_sym(a, b, |x, y| x <= y, CmpOp::IntLteq)
        }
        "gteq" => {
            let (a, b) = arg2!();
            int_cmp_or_sym(a, b, |x, y| x >= y, CmpOp::IntGteq)
        }
        "max_int" => {
            let (a, b) = arg2!();
            int_arith_or_sym(
                a,
                b,
                |x, y| x.clone().max(y.clone()),
                |a, b| {
                    let cond = Rc::new(BvExpr::int_cmp(CmpOp::IntGteq, a.clone(), b.clone()));
                    IntExpr::Ite(cond, Rc::new(a), Rc::new(b))
                },
            )
        }
        "min_int" => {
            let (a, b) = arg2!();
            int_arith_or_sym(
                a,
                b,
                |x, y| x.clone().min(y.clone()),
                |a, b| {
                    let cond = Rc::new(BvExpr::int_cmp(CmpOp::IntLteq, a.clone(), b.clone()));
                    IntExpr::Ite(cond, Rc::new(a), Rc::new(b))
                },
            )
        }

        "add_int" => {
            let (a, b) = arg2!();
            int_arith_or_sym(a, b, |x, y| BigInt::from(x + y), |a, b| a + b)
        }
        "sub_int" | "sub_nat" => {
            let (a, b) = arg2!();
            int_arith_or_sym(a, b, |x, y| BigInt::from(x - y), |a, b| a - b)
        }
        "mult_int" => {
            let (a, b) = arg2!();
            int_arith_or_sym(a, b, |x, y| BigInt::from(x * y), |a, b| a * b)
        }
        "tdiv_int" | "ediv_int" => {
            let (a, b) = arg2!();
            match (a.as_int(), b.as_int()) {
                (Some(x), Some(y)) => Some(int_val(BigInt::from(x / y))),
                _ => {
                    let ea = to_int_expr(a).unwrap();
                    let eb = to_int_expr(b).unwrap();
                    Some(sym_int(IntExpr::Binop(
                        IntBinop::Div,
                        Rc::new(ea),
                        Rc::new(eb),
                    )))
                }
            }
        }
        "tmod_int" | "emod_int" => {
            let (a, b) = arg2!();
            match (a.as_int(), b.as_int()) {
                (Some(x), Some(d)) => Some(int_val(BigInt::from(x % d))),
                _ => {
                    let ea = to_int_expr(a).unwrap();
                    let eb = to_int_expr(b).unwrap();
                    Some(sym_int(IntExpr::Binop(
                        IntBinop::Mod,
                        Rc::new(ea),
                        Rc::new(eb),
                    )))
                }
            }
        }
        "neg_int" => {
            let a = arg1!();
            match a {
                Val::Int(n) => Some(int_val(-n)),
                Val::SymInt(e) => Some(sym_int(-e)),
                _ => panic!("neg_int on non-integer: {:?}", a),
            }
        }
        "abs_int" => {
            let v = arg1!();
            match v.as_int() {
                Some(n) => Some(int_val(n.clone().abs())),
                None => Some(sym_int(IntExpr::Unop(
                    IntUnop::Abs,
                    Rc::new(to_int_expr(v).unwrap()),
                ))),
            }
        }
        "pow2" => {
            let n: u32 = arg1!().as_int()?.try_into().ok()?;
            Some(int_val(BigInt::from(1) << n))
        }
        "shl_int" => {
            let (a, b) = arg2!();
            match (a.as_int(), b.as_int()) {
                (Some(x), Some(y)) => {
                    let shift: u32 = y.try_into().unwrap();
                    Some(int_val(BigInt::from(x << shift)))
                }
                _ => {
                    let ea = to_int_expr(a).unwrap();
                    let eb = to_int_expr(b).unwrap();
                    Some(sym_int(ea << eb))
                }
            }
        }
        "shr_int" => {
            let (a, b) = arg2!();
            match (a.as_int(), b.as_int()) {
                (Some(x), Some(y)) => {
                    let shift: u32 = y.try_into().unwrap();
                    Some(int_val(BigInt::from(x >> shift)))
                }
                _ => {
                    let ea = to_int_expr(a).unwrap();
                    let eb = to_int_expr(b).unwrap();
                    Some(sym_int(ea >> eb))
                }
            }
        }
        "shl_mach_int" => {
            let (a, b) = arg2!();
            match (a.as_int(), b.as_int()) {
                (Some(x), Some(y)) => {
                    let x: i64 = x.try_into().unwrap();
                    let shift: u32 = y.try_into().unwrap();
                    Some(int_val(x << shift))
                }
                _ => {
                    let ea = to_int_expr(a).unwrap();
                    let eb = to_int_expr(b).unwrap();
                    Some(sym_int(ea << eb))
                }
            }
        }
        "shr_mach_int" => {
            let (a, b) = arg2!();
            match (a.as_int(), b.as_int()) {
                (Some(x), Some(y)) => {
                    let x: i64 = x.try_into().unwrap();
                    let shift: u32 = y.try_into().unwrap();
                    Some(int_val(x >> shift))
                }
                _ => {
                    let ea = to_int_expr(a).unwrap();
                    let eb = to_int_expr(b).unwrap();
                    Some(sym_int(ea >> eb))
                }
            }
        }

        "%i->%i64" | "%i64->%i" => {
            let a = arg1!();
            match a {
                Val::Int(_) => Some(a),
                Val::SymInt(_) => Some(a),
                _ => panic!("int coercion on non-integer: {:?}", a),
            }
        }

        "zeros" => {
            let n: u32 = arg1!().as_int()?.try_into().unwrap();
            Some(Val::Bits(Bv::zeros(n)))
        }
        "ones" => {
            let n: u32 = arg1!().as_int()?.try_into().unwrap();
            Some(Val::Bits(Bv::zeros(n).not()))
        }
        "undefined_bitvector" => {
            let n: u32 = arg1!().as_int()?.try_into().unwrap();
            Some(Val::Bits(Bv::zeros(n)))
        }
        "undefined_bool" => Some(Val::Bits(bv_false())),
        "undefined_int" | "undefined_nat" | "undefined_range" => Some(int_val(0)),
        "undefined_unit" => Some(Val::Unit),

        "eq_bits" => {
            let (a, b) = arg2!();
            match (to_bv(a), to_bv(b)) {
                (Some(ea), Some(eb)) => Some(sym_bv(BvExpr::cmp(CmpOp::Eq, ea, eb))),
                _ => panic!("eq_bits: non-bitvector args"),
            }
        }
        "neq_bits" => {
            let (a, b) = arg2!();
            match (to_bv(a), to_bv(b)) {
                (Some(ea), Some(eb)) => Some(sym_bv(BvExpr::cmp(CmpOp::Neq, ea, eb))),
                _ => panic!("neq_bits: non-bitvector args"),
            }
        }

        "shiftr" => {
            let (bits, shift) = arg2!();
            match (bits, shift) {
                (Val::Bits(bv), Val::Int(n)) => {
                    Some(Val::Bits(bv.shift_right(n.to_u32().unwrap())))
                }
                (bits, shift) => {
                    let ebv = to_bv(bits).unwrap();
                    let w = ebv.width();
                    Some(sym_bv(BvExpr::op(
                        BvOp::Lshr,
                        vec![ebv, BvExpr::Int2Bv(w, Rc::new(to_int_expr(shift).unwrap()))],
                    )))
                }
            }
        }
        "arith_shiftr" => {
            let (bits, shift) = arg2!();
            match (bits, shift) {
                (Val::Bits(bv), Val::Int(n)) => {
                    Some(Val::Bits(bv.arith_shift_right(n.to_u32().unwrap())))
                }
                (bits, shift) => {
                    let ebv = to_bv(bits).unwrap();
                    let w = ebv.width();
                    Some(sym_bv(BvExpr::op(
                        BvOp::Ashr,
                        vec![ebv, BvExpr::Int2Bv(w, Rc::new(to_int_expr(shift).unwrap()))],
                    )))
                }
            }
        }
        "shiftl" => {
            let (bits, shift) = arg2!();
            match (bits, shift) {
                (Val::Bits(bv), Val::Int(n)) => Some(Val::Bits(bv.shift_left(n.to_u32().unwrap()))),
                (bits, shift) => {
                    let ebv = to_bv(bits).unwrap();
                    let w = ebv.width();
                    Some(sym_bv(BvExpr::op(
                        BvOp::Shl,
                        vec![ebv, BvExpr::Int2Bv(w, Rc::new(to_int_expr(shift).unwrap()))],
                    )))
                }
            }
        }
        "add_bits_int" | "sub_bits_int" => {
            let (bits, n) = arg2!();
            let op = if name == "add_bits_int" {
                BvOp::Add
            } else {
                BvOp::Sub
            };
            let ebv = to_bv(bits).unwrap();
            let w = ebv.width();
            let en = BvExpr::Int2Bv(w, Rc::new(to_int_expr(n).unwrap()));
            Some(sym_bv(BvExpr::op(op, vec![ebv, en])))
        }
        "undefined_vector" => {
            let (len, init) = arg2!();
            let n: usize = len.as_int()?.try_into().unwrap();
            Some(Val::Vec(vec![init; n]))
        }
        "monomorphize" => Some(arg1!()),
        "add_bits" => binop_bits_or_sym(args, Bv::add, BvOp::Add),
        "sub_bits" => binop_bits_or_sym(args, Bv::sub, BvOp::Sub),
        "and_bits" => binop_bits_or_sym(args, Bv::and, BvOp::And),
        "or_bits" => binop_bits_or_sym(args, Bv::or, BvOp::Or),
        "xor_bits" => binop_bits_or_sym(args, Bv::xor, BvOp::Xor),
        "not_bits" => match arg1!() {
            Val::Bits(bv) => Some(Val::Bits(bv.not())),
            Val::SymBv(e) => Some(sym_bv(BvExpr::op(BvOp::Not, vec![e]))),
            _ => None,
        },
        "append" | "append_64" => {
            let (a, b) = arg2!();
            Some(sym_bv(BvExpr::concat(vec![
                to_bv(b).unwrap(),
                to_bv(a).unwrap(),
            ])))
        }

        "sail_unsigned" => {
            let a = arg1!();
            match a {
                Val::Bits(bv) => Some(Val::Int(bv.unsigned())),
                Val::SymBv(e) => Some(sym_int(IntExpr::bv2nat(e))),
                _ => panic!("sail_unsigned on non-bitvector: {:?}", a),
            }
        }
        "sail_signed" => {
            let a = arg1!();
            match a {
                Val::Bits(bv) => Some(Val::Int(bv.signed())),
                Val::SymBv(e) => Some(sym_int(IntExpr::bv2int(e))),
                _ => panic!("sail_signed on non-bitvector: {:?}", a),
            }
        }
        "zero_extend" => {
            let (a, b) = arg2!();
            let new_len: u32 = b.as_int()?.try_into().unwrap();
            match a {
                Val::Bits(bv) => Some(Val::Bits(bv.zero_extend(new_len))),
                Val::SymBv(e) => {
                    let old = e.width();
                    if new_len > old {
                        let zeros = BvExpr::Lit(Bv::zeros(new_len - old));
                        Some(sym_bv(BvExpr::concat(vec![e, zeros])))
                    } else {
                        Some(sym_bv(e))
                    }
                }
                _ => None,
            }
        }
        "sign_extend" => {
            let (a, b) = arg2!();
            let new_len: u32 = b.as_int()?.try_into().unwrap();
            match a {
                Val::Bits(bv) => {
                    let sign = bv.width() > 0 && bv.bit(bv.width() - 1);
                    let mut result = bv.zero_extend(new_len);
                    if sign {
                        for i in bv.width()..new_len {
                            result.set_bit(i, true);
                        }
                    }
                    Some(Val::Bits(result))
                }
                Val::SymBv(e) => {
                    let old_w = e.width();
                    if new_len <= old_w {
                        Some(sym_bv(BvExpr::extract(0..new_len, e)))
                    } else {
                        let ext = new_len - old_w;
                        let e = Rc::new(e);
                        let sign_bit = BvExpr::extract(old_w - 1..old_w, e.clone());
                        let ones = BvExpr::Lit(Bv::from_u64(u64::MAX, ext));
                        let zeros = BvExpr::Lit(Bv::zeros(ext));
                        let fill = BvExpr::Ite(Rc::new(sign_bit), Rc::new(ones), Rc::new(zeros));
                        Some(sym_bv(BvExpr::concat(vec![(*e).clone(), fill])))
                    }
                }
                _ => None,
            }
        }
        "sail_truncate" => {
            let (a, b) = arg2!();
            let new_len: u32 = b.as_int()?.try_into().unwrap();
            match a {
                Val::Bits(bv) => Some(Val::Bits(bv.slice(0, new_len))),
                Val::SymBv(e) => Some(sym_bv(BvExpr::extract(0..new_len, e))),
                _ => None,
            }
        }
        "sail_truncateLSB" => {
            let (a, b) = arg2!();
            let new_len: u32 = b.as_int()?.try_into().unwrap();
            match a {
                Val::Bits(bv) => {
                    let from = bv.width() - new_len;
                    Some(Val::Bits(bv.slice(from, new_len)))
                }
                Val::SymBv(e) => {
                    let total = e.width();
                    Some(sym_bv(BvExpr::extract(total - new_len..total, e)))
                }
                _ => None,
            }
        }
        "length" | "bitvector_length" => {
            let a = arg1!();
            match a {
                Val::Bits(bv) => Some(int_val(bv.width() as i128)),
                Val::SymBv(e) => Some(int_val(e.width() as i128)),
                _ => panic!("length on non-bitvector: {:?}", a),
            }
        }
        "replicate_bits" => {
            let (a, b) = arg2!();
            let count: usize = b.as_int()?.try_into().unwrap();
            match a {
                Val::Bits(bv) => {
                    let mut result = bv.clone();
                    for _ in 1..count {
                        result = result.append(&bv);
                    }
                    Some(Val::Bits(result))
                }
                _ => {
                    let e = to_bv(a).unwrap();
                    Some(sym_bv(BvExpr::concat(vec![e; count])))
                }
            }
        }

        "slice" => {
            let bv = args.remove(0);
            let start: u32 = args.remove(0).as_int()?.try_into().unwrap();
            let len: u32 = args.remove(0).as_int()?.try_into().unwrap();
            match bv {
                Val::Bits(b) => Some(Val::Bits(b.slice(start, len))),
                Val::SymBv(e) => Some(sym_bv(BvExpr::extract(start..start + len, e))),
                _ => None,
            }
        }
        "vector_subrange" => {
            let bv = args.remove(0);
            let hi: u32 = args.remove(0).as_int()?.try_into().unwrap();
            let lo: u32 = args.remove(0).as_int()?.try_into().unwrap();
            match bv {
                Val::Bits(b) => Some(Val::Bits(b.slice(lo, hi - lo + 1))),
                Val::SymBv(e) => Some(sym_bv(BvExpr::extract(lo..hi + 1, e))),
                _ => None,
            }
        }
        "get_slice_int" => {
            let len: u32 = args.remove(0).as_int()?.try_into().unwrap();
            let int_val = args.remove(0);
            let start: u32 = args.remove(0).as_int()?.try_into().unwrap();
            match int_val {
                Val::Int(n) => Some(Val::Bits(Bv::get_slice_int(len, &n, start))),
                Val::SymInt(e) => {
                    if start == 0 {
                        Some(sym_bv(BvExpr::int2bv(len, e)))
                    } else {
                        let shifted = e >> IntExpr::Lit(BigInt::from(start as i128));
                        Some(sym_bv(BvExpr::int2bv(len, shifted)))
                    }
                }
                _ => panic!("get_slice_int on non-integer: {:?}", int_val),
            }
        }
        "set_slice" => panic!("builtin 'set_slice' not implemented"),
        // set_slice_int(len, int, n, update) -> int
        // Writes bitvector `update` into `int` at bit position `n`.
        // Pure integer arithmetic:
        //   result = (int >> (n+w)) << (n+w)   -- bits above the window
        //          + bv2nat(update) << n        -- the update
        //          + int mod 2^n                -- bits below the window
        "set_slice_int" => {
            let _len: u32 = args.remove(0).as_int()?.try_into().unwrap();
            let int_val = args.remove(0);
            let n: u32 = args.remove(0).as_int()?.try_into().unwrap();
            let update = args.remove(0);
            let update_width = match &update {
                Val::Bits(b) => b.width(),
                Val::SymBv(e) => e.width(),
                _ => panic!("set_slice_int: update is not a bitvector: {:?}", update),
            };
            let int_e = to_int_expr(int_val).unwrap();
            let upd_e = match update {
                Val::Bits(b) => IntExpr::Lit(b.to_bigint()),
                Val::SymBv(e) => IntExpr::bv2nat(e),
                _ => unreachable!(),
            };
            let n_plus_w = n + update_width;
            let above = (int_e.clone() >> IntExpr::Lit(BigInt::from(n_plus_w)))
                << IntExpr::Lit(BigInt::from(n_plus_w));
            let middle = upd_e << IntExpr::Lit(BigInt::from(n));
            let below = IntExpr::Binop(
                IntBinop::Mod,
                Rc::new(int_e),
                Rc::new(IntExpr::Lit(BigInt::from(1) << n)),
            );
            Some(sym_int(above + middle + below))
        }
        "vector_update_subrange" => {
            let base = args.remove(0);
            let hi: u32 = args.remove(0).as_int()?.try_into().unwrap();
            let lo: u32 = args.remove(0).as_int()?.try_into().unwrap();
            let val = args.remove(0);
            match (base, val) {
                (Val::Bits(b), Val::Bits(v)) => Some(Val::Bits(b.update_subrange(lo, &v))),
                (base, val) => {
                    let base_expr = to_bv(base).unwrap();
                    let val_expr = to_bv(val).unwrap();
                    let w = base_expr.width();
                    let base_expr = Rc::new(base_expr);
                    let mut parts = Vec::new();
                    if lo > 0 {
                        parts.push(BvExpr::extract(0..lo, base_expr.clone()));
                    }
                    parts.push(val_expr);
                    if hi + 1 < w {
                        parts.push(BvExpr::extract(hi + 1..w, base_expr));
                    }
                    Some(sym_bv(BvExpr::concat(parts)))
                }
            }
        }
        "vector_access" => {
            let (a, b) = arg2!();
            let idx: u32 = b.as_int()?.try_into().unwrap();
            match a {
                Val::Bits(bv) => Some(Val::Bits(Bv::from_bool(bv.bit(idx)))),
                Val::Vec(v) => Some(v[idx as usize].clone()),
                Val::SymBv(e) => Some(sym_bv(BvExpr::extract(idx..idx + 1, e))),
                a => panic!("vector_access: unexpected args: {:?} {:?}", a, idx),
            }
        }
        "vector_update" => {
            let vec = args.remove(0);
            let idx: u32 = args.remove(0).as_int()?.try_into().unwrap();
            let val = args.remove(0);
            match vec {
                Val::Vec(mut v) => {
                    v[idx as usize] = val;
                    Some(Val::Vec(v))
                }
                Val::Bits(_) | Val::SymBv(_) => {
                    let ebv = to_bv(vec).unwrap();
                    let eval = to_bv(val).expect("vector_update on bv with non-bv value");
                    let w = ebv.width();
                    let ebv = Rc::new(ebv);
                    let mut parts = Vec::new();
                    if idx > 0 {
                        parts.push(BvExpr::extract(0..idx, ebv.clone()));
                    }
                    parts.push(eval);
                    if idx + 1 < w {
                        parts.push(BvExpr::extract(idx + 1..w, ebv));
                    }
                    Some(sym_bv(BvExpr::concat(parts)))
                }
                v => panic!("vector_update on non-Vec/Bits: {:?}", v),
            }
        }

        "optimistic_assert" | "pessimistic_assert" | "assume" => Some(Val::Unit),
        "sail_putchar" | "print_endline" | "print" | "prerr" | "prerr_endline" | "print_string"
        | "prerr_string" | "print_int" | "prerr_int" | "print_bits" | "prerr_bits" => {
            Some(Val::Unit)
        }

        "count_leading_zeros" => match arg1!() {
            Val::Bits(bv) => Some(int_val(bv.leading_zeros() as i128)),
            _ => None,
        },
        "eq_string" => {
            let (a, b) = arg2!();
            match (a, b) {
                (Val::String(x), Val::String(y)) => Some(bool_val(x == y)),
                _ => None,
            }
        }
        "string_of_bits" | "hex_str" | "dec_str" => Some(Val::String(String::new())),
        "concat_str" => {
            let (a, b) = arg2!();
            match (a, b) {
                (Val::String(x), Val::String(y)) => Some(Val::String(x + &y)),
                _ => None,
            }
        }

        "platform_read_mem"
        | "platform_write_mem"
        | "platform_read_mem_ifetch"
        | "platform_read_mem_exclusive"
        | "platform_write_mem_exclusive"
        | "branch_announce"
        | "address_announce"
        | "read_register_from_vector"
        | "write_register_from_vector"
        | "mark_register"
        | "mark_register_pair"
        | "sail_translation_start"
        | "sail_translation_end"
        | "sail_barrier"
        | "sail_cache_op"
        | "sail_tlbi"
        | "sail_take_exception"
        | "sail_return_exception"
        | "emulator_write_tag" => Some(Val::Unit),

        "write_mem" | "write_mem_exclusive" => Some(Val::Bits(bv_true())),

        "read_mem" | "read_mem_ifetch" => {
            // args: (request, addr_size, addr, data_size_bytes)
            let n = args[3].as_int()?;
            let n_bytes: u32 = n.try_into().unwrap();
            Some(sym_bv(BvExpr::Var(format!("mem_{}", n), n_bytes * 8)))
        }

        "undefined_real" => Some(Val::Real(Rational::new())),
        "%string->%real" => match arg1!() {
            Val::String(s) => {
                let r: Rational = s
                    .parse()
                    .unwrap_or_else(|_| panic!("%string->%real: can't parse {:?}", s));
                Some(Val::Real(r))
            }
            a => panic!("%string->%real on non-string: {:?}", a),
        },
        "to_real" => {
            let v = arg1!();
            match v {
                Val::Int(n) => Some(Val::Real(Rational::from(n))),
                Val::Bits(bv) => Some(Val::Real(Rational::from(bv.signed()))),
                _ => Some(sym_real(RealExpr::FromInt(Rc::new(
                    to_int_expr(v).unwrap(),
                )))),
            }
        }
        "eq_real" => real_cmp(args, CmpOp::Eq),
        "lt_real" => real_cmp(args, CmpOp::IntLt),
        "gt_real" => real_cmp(args, CmpOp::IntGt),
        "gteq_real" => real_cmp(args, CmpOp::IntGteq),
        "add_real" => real_binop(args, |x, y| x + y, RealBinop::Add),
        "sub_real" => real_binop(args, |x, y| x - y, RealBinop::Sub),
        "mult_real" => real_binop(args, |x, y| x * y, RealBinop::Mul),
        "div_real" => real_binop(args, |x, y| x / y, RealBinop::Div),
        "neg_real" => real_unop(args, |x| -x, RealUnop::Neg),
        "abs_real" => real_unop(args, |x| x.abs(), RealUnop::Abs),
        "sqrt_real" => real_unop(
            args,
            |x| Rational::from_f64(x.to_f64().sqrt()).unwrap(),
            RealUnop::Sqrt,
        ),
        "real_power" => {
            let (a, b) = arg2!();
            match (a, b) {
                (Val::Real(x), Val::Int(n)) => {
                    if x == 2 && n == 1_000_000 {
                        return Some(Val::Real(REAL_INFINITY.clone()));
                    }
                    let n: i32 = n.to_i32().unwrap();
                    let (n_abs, invert) = if n >= 0 {
                        (n as u32, false)
                    } else {
                        ((-n) as u32, true)
                    };
                    let mut base = x;
                    let mut exp = n_abs;
                    let mut result = Rational::from(1);
                    while exp > 0 {
                        if exp & 1 == 1 {
                            result *= &base;
                        }
                        base = Rational::from(&base * &base);
                        exp >>= 1;
                    }
                    if invert {
                        result.recip_mut();
                    }
                    Some(Val::Real(result))
                }
                (a, b) => {
                    let ea = to_real_expr(a).unwrap();
                    let eb = to_int_expr(b).unwrap();
                    Some(sym_real(RealExpr::Pow(Rc::new(ea), Rc::new(eb))))
                }
            }
        }
        "round_down" => match arg1!() {
            Val::Real(x) => Some(int_val(x.floor().numer().clone())),
            Val::SymReal(e) => Some(sym_int(IntExpr::Floor(Rc::new(e)))),
            a => panic!("round_down on non-real: {:?}", a),
        },
        "round_up" => match arg1!() {
            Val::Real(x) => Some(int_val(x.ceil().numer().clone())),
            Val::SymReal(e) => Some(sym_int(IntExpr::Ceil(Rc::new(e)))),
            a => panic!("round_up on non-real: {:?}", a),
        },

        "cons" => {
            let (x, xs) = arg2!();
            match xs {
                Val::List(mut xs) => {
                    xs.insert(0, x);
                    Some(Val::List(xs))
                }
                Val::Unit => Some(Val::List(vec![x])),
                _ => panic!("cons on non-list: {:?}", xs),
            }
        }

        "eq_anything" | "neq_anything" => {
            let (a, b) = arg2!();
            let result = eq_anything(a, b);
            if name == "neq_anything" {
                Some(match result {
                    Val::Bits(bv) => Val::Bits(bv.not()),
                    Val::SymBv(e) => sym_bv(BvExpr::op(BvOp::Not, vec![e])),
                    _ => unreachable!(),
                })
            } else {
                Some(result)
            }
        }

        "internal_pick" => {
            // TODO: incorrectly picks the first element instead of branching execution for
            // each option. Correct implementation requires builtins to be able to fork the
            // ExecTree, which needs tail-recursive execute(). In the ARM IR, internal_pick
            // is only used to initialize UNKNOWN descriptor fields (SecurityState,
            // AccessType, etc.), so this doesn't affect register output semantics.
            match arg1!() {
                Val::List(xs) => Some(xs.into_iter().next().expect("internal_pick on empty list")),
                v => panic!("internal_pick on non-list: {:?}", v),
            }
        }

        _ => panic!("unimplemented builtin: {}", name),
    }
}

fn eq_anything(a: Val, b: Val) -> Val {
    match (a, b) {
        (Val::Bits(x), Val::Bits(y)) => Val::Bits(Bv::from_bool(x == y)),
        (Val::Int(x), Val::Int(y)) => Val::Bits(Bv::from_bool(x == y)),
        (Val::Unit, Val::Unit) => Val::Bits(bv_true()),
        (Val::Enum(x), Val::Enum(y)) => Val::Bits(Bv::from_bool(x == y)),
        (Val::Ctor(xn, xv), Val::Ctor(yn, yv)) => {
            if xn != yn {
                Val::Bits(bv_false())
            } else {
                eq_anything(*xv, *yv)
            }
        }
        (Val::Struct(xs), Val::Struct(ys)) => {
            let all_eq = xs.into_iter().all(|(k, xv)| {
                let yv = ys[&k].clone();
                match eq_anything(xv, yv) {
                    Val::Bits(b) => b == bv_true(),
                    _ => false,
                }
            });
            Val::Bits(Bv::from_bool(all_eq))
        }
        (Val::List(xs), Val::List(ys)) => Val::Bits(Bv::from_bool(
            xs.len() == ys.len()
                && xs
                    .into_iter()
                    .zip(ys)
                    .all(|(x, y)| matches!(eq_anything(x, y), Val::Bits(b) if b == bv_true())),
        )),
        (Val::List(xs), Val::Unit) | (Val::Unit, Val::List(xs)) => {
            Val::Bits(Bv::from_bool(xs.is_empty()))
        }
        (Val::SymBv(a), Val::SymBv(b)) => sym_bv(BvExpr::cmp(CmpOp::Eq, a, b)),
        (Val::SymBv(a), Val::Bits(b)) => sym_bv(BvExpr::cmp(CmpOp::Eq, a, BvExpr::Lit(b))),
        (Val::Bits(a), Val::SymBv(b)) => sym_bv(BvExpr::cmp(CmpOp::Eq, BvExpr::Lit(a), b)),
        (_, _) => Val::Bits(bv_false()),
    }
}

fn real_binop(
    mut args: Vec<Val>,
    concrete: fn(Rational, Rational) -> Rational,
    op: RealBinop,
) -> Option<Val> {
    let a = args.remove(0);
    let b = args.remove(0);
    match (a, b) {
        (Val::Real(x), Val::Real(y)) => Some(Val::Real(concrete(x, y))),
        (a, b) => {
            let ea = to_real_expr(a).unwrap();
            let eb = to_real_expr(b).unwrap();
            Some(sym_real(RealExpr::Binop(op, Rc::new(ea), Rc::new(eb))))
        }
    }
}

fn real_unop(mut args: Vec<Val>, concrete: fn(Rational) -> Rational, op: RealUnop) -> Option<Val> {
    let a = args.remove(0);
    match a {
        Val::Real(x) => Some(Val::Real(concrete(x))),
        a => Some(sym_real(RealExpr::Unop(
            op,
            Rc::new(to_real_expr(a).unwrap()),
        ))),
    }
}

fn real_cmp(mut args: Vec<Val>, op: CmpOp) -> Option<Val> {
    let a = args.remove(0);
    let b = args.remove(0);
    match (&a, &b) {
        (Val::Real(x), Val::Real(y)) => {
            let result = match op {
                CmpOp::Eq => x == y,
                CmpOp::Neq => x != y,
                CmpOp::IntLt => x < y,
                CmpOp::IntGt => x > y,
                CmpOp::IntLteq => x <= y,
                CmpOp::IntGteq => x >= y,
                _ => panic!("real_cmp: unexpected op {:?}", op),
            };
            Some(bool_val(result))
        }
        _ => {
            let ea = to_real_expr(a).unwrap();
            let eb = to_real_expr(b).unwrap();
            Some(sym_bv(BvExpr::real_cmp(op, ea, eb)))
        }
    }
}

/// Handle isla-lib internal primitives (interned Name constants, not extern strings).
pub fn eval_internal(fn_name: isla_lib::ir::Name, mut args: Vec<Val>) -> Option<Val> {
    use isla_lib::ir::{
        BITVECTOR_UPDATE, INTERNAL_VECTOR_INIT, INTERNAL_VECTOR_UPDATE, SAIL_ASSERT,
    };
    if fn_name == SAIL_ASSERT {
        return Some(Val::Unit);
    }
    if fn_name == BITVECTOR_UPDATE {
        let bv = args.remove(0);
        let idx: u32 = args.remove(0).as_int()?.try_into().unwrap();
        let bit = args.remove(0);
        match (bv, bit) {
            (Val::Bits(mut b), Val::Bits(v)) if v.width() == 1 => {
                b.set_bit(idx, v.bit(0));
                Some(Val::Bits(b))
            }
            (bv, bit) if matches!(&bv, Val::Bits(_) | Val::SymBv(_)) => {
                let bv_expr = to_bv(bv).unwrap();
                let w = bv_expr.width();
                let bit_bv =
                    to_bv(bit).unwrap_or_else(|| panic!("bitvector_update: bit is not a bv"));
                let bv_expr = Rc::new(bv_expr);
                let mut parts = Vec::new();
                if idx > 0 {
                    parts.push(BvExpr::extract(0..idx, bv_expr.clone()));
                }
                parts.push(bit_bv);
                if idx + 1 < w {
                    parts.push(BvExpr::extract(idx + 1..w, bv_expr));
                }
                let result = BvExpr::concat(parts);
                Some(sym_bv(result))
            }
            (bv, bit) => panic!("bitvector_update: unexpected args: {:?} {:?}", bv, bit),
        }
    } else if fn_name == INTERNAL_VECTOR_INIT {
        let n: usize = args.remove(0).as_int()?.try_into().unwrap();
        Some(Val::Vec(vec![Val::Unit; n]))
    } else if fn_name == INTERNAL_VECTOR_UPDATE {
        let vec = args.remove(0);
        let idx: usize = args.remove(0).as_int()?.try_into().unwrap();
        let val = args.remove(0);
        match vec {
            Val::Vec(mut v) => {
                v[idx] = val;
                Some(Val::Vec(v))
            }
            _ => panic!("internal_vector_update on non-Vec: {:?}", vec),
        }
    } else {
        None
    }
}

fn binop_bits_or_sym<F>(mut args: Vec<Val>, f: F, sym_op: BvOp) -> Option<Val>
where
    F: Fn(&Bv, &Bv) -> Bv,
{
    let a = args.remove(0);
    let b = args.remove(0);
    match (a, b) {
        (Val::Bits(x), Val::Bits(y)) => Some(Val::Bits(f(&x, &y))),
        (a, b) => match (to_bv(a), to_bv(b)) {
            (Some(ea), Some(eb)) => Some(sym_bv(BvExpr::op(sym_op, vec![ea, eb]))),
            _ => None,
        },
    }
}

fn int_arith_or_sym<F, G>(a: Val, b: Val, concrete: F, symbolic: G) -> Option<Val>
where
    F: Fn(&BigInt, &BigInt) -> BigInt,
    G: Fn(IntExpr, IntExpr) -> IntExpr,
{
    match (a.as_int(), b.as_int()) {
        (Some(x), Some(y)) => Some(Val::Int(concrete(x, y))),
        _ => {
            let ea = to_int_expr(a.clone())
                .unwrap_or_else(|| panic!("int_arith: not an integer: {:?}", a));
            let eb = to_int_expr(b.clone())
                .unwrap_or_else(|| panic!("int_arith: not an integer: {:?}", b));
            Some(sym_int(symbolic(ea, eb)))
        }
    }
}

fn int_cmp_or_sym<F>(a: Val, b: Val, concrete: F, sym_op: CmpOp) -> Option<Val>
where
    F: Fn(&BigInt, &BigInt) -> bool,
{
    match (a.as_int(), b.as_int()) {
        (Some(x), Some(y)) => Some(bool_val(concrete(x, y))),
        _ => {
            let ea = to_int_expr(a.clone())
                .unwrap_or_else(|| panic!("int_cmp: not an integer: {:?}", a));
            let eb = to_int_expr(b.clone())
                .unwrap_or_else(|| panic!("int_cmp: not an integer: {:?}", b));
            Some(sym_bv(BvExpr::int_cmp(sym_op, ea, eb)))
        }
    }
}

/// Compute RecipSqrtEstimate for the non-increased-precision path.
fn recip_sqrt_estimate(a_in: i64) -> i64 {
    let a = if a_in < 256 {
        a_in * 2 + 1
    } else {
        let even = (a_in >> 1) << 1;
        (even + 1) * 2
    };
    let bound: i64 = 1 << 28;
    let mut b: i64 = 512;
    while a * (b + 1) * (b + 1) < bound {
        b += 1;
    }
    (b + 1) / 2
}

/// Intercept known Sail functions that contain loops we can't symbolically unroll.
/// Returns Some(result) if the function is handled, None to fall through to normal execution.
pub fn try_sail_builtin(name: &str, args: &[Val]) -> Option<Val> {
    match name {
        // FPRSqrtEstimate(operand: bv, fpcr: FPCRType) -> bv
        // Contains a subnormal-normalization loop that iterates up to 52 times,
        // which causes excessive branching for symbolic operands. Return a fresh
        // symbolic variable of the correct output width instead.
        "FPRSqrtEstimate" => {
            let operand = to_bv(args[0].clone())?;
            let width = operand.width();
            Some(Val::SymBv(BvExpr::Apply("FPRSqrtEstimate".to_string(), Rc::new(operand), width)))
        }
        // RecipSqrtEstimate(a_in: int, increasedprecision: bool) -> int
        // The non-increased-precision path has a loop: b starts at 512,
        // increments while a*(b+1)^2 < 2^28, then returns (b+1)/2.
        // We compute this directly as integer sqrt.
        "RecipSqrtEstimate" => {
            let a_in = &args[0];
            let increased = &args[1];
            if increased.is_true() != Some(false) {
                return None;
            }
            if let Some(a_in) = a_in.as_int() {
                Some(Val::Int(BigInt::from(recip_sqrt_estimate(a_in.to_i64().unwrap()))))
            } else {
                // a_in is symbolic — build result as concrete function of the int expression
                let a_expr = to_int_expr(a_in.clone())?;
                // Compute result for all valid a_in in [128, 512) and build ITE chain
                let mut result = IntExpr::Lit(BigInt::from(0));
                for a_val in (128..512i64).rev() {
                    let r = recip_sqrt_estimate(a_val);
                    let cond = BvExpr::int_cmp(
                        CmpOp::Eq,
                        a_expr.clone(),
                        IntExpr::Lit(BigInt::from(a_val)),
                    );
                    result = IntExpr::Ite(
                        Rc::new(cond),
                        Rc::new(IntExpr::Lit(BigInt::from(r))),
                        Rc::new(result),
                    );
                }
                Some(sym_int(result))
            }
        }
        _ => None,
    }
}
