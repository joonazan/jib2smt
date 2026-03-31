// Mapping from Sail builtin extern names to implementations.

use crate::val::*;

fn bool_val(b: bool) -> Val { Val::Bits(Bv::from_bool(b)) }
fn int_val(n: impl Into<BigInt>) -> Val { Val::Int(n.into()) }

pub fn eval_builtin(name: &str, mut args: Vec<Val>) -> Option<Val> {
    macro_rules! arg1 { () => { args.remove(0) }; }
    macro_rules! arg2 { () => {{ let a = args.remove(0); let b = args.remove(0); (a, b) }}; }

    match name {
        "eq_bool" => {
            let (a, b) = arg2!();
            match (a, b) {
                (Val::Bits(x), Val::Bits(y)) if x.width() == 1 && y.width() == 1 => Some(bool_val(x == y)),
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
            match (a, b) {
                (Val::Bits(x), Val::Bits(y)) => Some(Val::Bits(x.and(&y))),
                (a, b) => match (to_bv(a), to_bv(b)) {
                    (Some(ea), Some(eb)) => Some(sym_bv(BvExpr::op(BvOp::And, vec![ea, eb]))),
                    _ => None,
                },
            }
        }
        "or_bool" => {
            let (a, b) = arg2!();
            match (a, b) {
                (Val::Bits(x), Val::Bits(y)) => Some(Val::Bits(x.or(&y))),
                (a, b) => match (to_bv(a), to_bv(b)) {
                    (Some(ea), Some(eb)) => Some(sym_bv(BvExpr::op(BvOp::Or, vec![ea, eb]))),
                    _ => None,
                },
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
            Some(int_val(as_int(&a)?.max(as_int(&b)?).clone()))
        }
        "min_int" => {
            let (a, b) = arg2!();
            Some(int_val(as_int(&a)?.min(as_int(&b)?).clone()))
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
            match (as_int(&a), as_int(&b)) {
                (Some(x), Some(y)) => Some(int_val(BigInt::from(x / y))),
                _ => {
                    let ea = to_int_expr(a).unwrap();
                    let eb = to_int_expr(b).unwrap();
                    Some(sym_int(IntExpr::Div(Box::new(ea), Box::new(eb))))
                }
            }
        }
        "tmod_int" | "emod_int" => {
            let (a, b) = arg2!();
            let d = as_int(&b)?;
            if *d == 0 { return None; }
            Some(int_val(BigInt::from(as_int(&a)? % d)))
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
            Some(int_val(as_int(&arg1!())?.clone().abs()))
        }
        "pow2" => {
            let n: u32 = as_int(&arg1!())?.try_into().ok()?;
            Some(int_val(BigInt::from(1) << n))
        }
        "shl_int" => {
            let (a, b) = arg2!();
            match (as_int(&a), as_int(&b)) {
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
            match (as_int(&a), as_int(&b)) {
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
            match (as_int(&a), as_int(&b)) {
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
            match (as_int(&a), as_int(&b)) {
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
            let n: u32 = as_int(&arg1!())?.try_into().unwrap();
            Some(Val::Bits(Bv::zeros(n)))
        }
        "ones" => {
            let n: u32 = as_int(&arg1!())?.try_into().unwrap();
            Some(Val::Bits(Bv::zeros(n).not()))
        }
        "undefined_bitvector" => {
            let n: u32 = as_int(&arg1!())?.try_into().unwrap();
            Some(Val::Bits(Bv::zeros(n)))
        }
        "undefined_bool" => Some(Val::Bits(bv_false())),
        "undefined_int" | "undefined_nat" => Some(int_val(0)),
        "undefined_unit" => Some(Val::Unit),

        "eq_bits" => {
            let (a, b) = arg2!();
            match (&a, &b) {
                (Val::Bits(x), Val::Bits(y)) => Some(bool_val(x == y)),
                _ => match (to_bv(a.clone()), to_bv(b.clone())) {
                    (Some(ea), Some(eb)) => Some(sym_bv(BvExpr::cmp(CmpOp::Eq, ea, eb))),
                    _ => panic!("eq_bits: non-bitvector args: {:?} {:?}", a, b),
                },
            }
        }
        "neq_bits" => {
            let (a, b) = arg2!();
            match (&a, &b) {
                (Val::Bits(x), Val::Bits(y)) => Some(bool_val(x != y)),
                _ => match (to_bv(a.clone()), to_bv(b.clone())) {
                    (Some(ea), Some(eb)) => Some(sym_bv(BvExpr::cmp(CmpOp::Neq, ea, eb))),
                    _ => panic!("neq_bits: non-bitvector args: {:?} {:?}", a, b),
                },
            }
        }

        "add_bits" => binop_bits_or_sym(args, Bv::add, BvOp::Add),
        "sub_bits" => binop_bits_or_sym(args, Bv::sub, BvOp::Sub),
        "and_bits" => binop_bits_or_sym(args, Bv::and, BvOp::And),
        "or_bits"  => binop_bits_or_sym(args, Bv::or, BvOp::Or),
        "xor_bits" => binop_bits_or_sym(args, Bv::xor, BvOp::Xor),
        "not_bits" => match arg1!() {
            Val::Bits(bv) => Some(Val::Bits(bv.not())),
            Val::SymBv(e) => Some(sym_bv(BvExpr::op(BvOp::Not, vec![e]))),
            _ => None,
        },
        "append" | "append_64" => {
            let (a, b) = arg2!();
            match (a, b) {
                (Val::Bits(x), Val::Bits(y)) => Some(Val::Bits(x.append(&y))),
                (a, b) => Some(sym_bv(BvExpr::concat(vec![to_bv(a).unwrap(), to_bv(b).unwrap()]))),
            }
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
            let new_len: u32 = as_int(&b)?.try_into().unwrap();
            match a {
                Val::Bits(bv) => Some(Val::Bits(bv.zero_extend(new_len))),
                Val::SymBv(e) => {
                    let old = e.width();
                    if new_len > old {
                        let zeros = BvExpr::Lit(Bv::zeros(new_len - old));
                        Some(sym_bv(BvExpr::concat(vec![zeros, e])))
                    } else {
                        Some(sym_bv(e))
                    }
                }
                _ => None,
            }
        }
        "sign_extend" => {
            let (a, b) = arg2!();
            let new_len: u32 = as_int(&b)?.try_into().unwrap();
            match a {
                Val::Bits(bv) => {
                    let sign = bv.width() > 0 && bv.bit(bv.width() - 1);
                    let mut result = bv.zero_extend(new_len);
                    if sign {
                        for i in bv.width()..new_len { result.set_bit(i, true); }
                    }
                    Some(Val::Bits(result))
                }
                _ => None,
            }
        }
        "sail_truncate" => {
            let (a, b) = arg2!();
            let new_len: u32 = as_int(&b)?.try_into().unwrap();
            match a {
                Val::Bits(bv) => Some(Val::Bits(bv.slice(0, new_len))),
                Val::SymBv(e) => Some(sym_bv(BvExpr::extract(new_len - 1, 0, e))),
                _ => None,
            }
        }
        "sail_truncateLSB" => {
            let (a, b) = arg2!();
            let new_len: u32 = as_int(&b)?.try_into().unwrap();
            match a {
                Val::Bits(bv) => {
                    let from = bv.width() - new_len;
                    Some(Val::Bits(bv.slice(from, new_len)))
                }
                Val::SymBv(e) => {
                    let total = e.width();
                    Some(sym_bv(BvExpr::extract(total - 1, total - new_len, e)))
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
            let bv = a.as_bits()?;
            let count: usize = as_int(&b)?.try_into().unwrap();
            let mut result = bv.clone();
            for _ in 1..count { result = result.append(bv); }
            Some(Val::Bits(result))
        }

        "slice" => {
            let bv = args.remove(0);
            let start: u32 = as_int(&args.remove(0))?.try_into().unwrap();
            let len: u32 = as_int(&args.remove(0))?.try_into().unwrap();
            match bv {
                Val::Bits(b) => Some(Val::Bits(b.slice(start, len))),
                Val::SymBv(e) => Some(sym_bv(BvExpr::extract(start + len - 1, start, e))),
                _ => None,
            }
        }
        "vector_subrange" => {
            let bv = args.remove(0);
            let hi: u32 = as_int(&args.remove(0))?.try_into().unwrap();
            let lo: u32 = as_int(&args.remove(0))?.try_into().unwrap();
            match bv {
                Val::Bits(b) => Some(Val::Bits(b.slice(lo, hi - lo + 1))),
                Val::SymBv(e) => Some(sym_bv(BvExpr::extract(hi, lo, e))),
                _ => None,
            }
        }
        "get_slice_int" => {
            let len: u32 = as_int(&args.remove(0))?.try_into().unwrap();
            let int_val = args.remove(0);
            let start: u32 = as_int(&args.remove(0))?.try_into().unwrap();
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
        "set_slice" | "set_slice_int" => panic!("builtin '{}' not implemented", name),
        "vector_update_subrange" => {
            let base = args.remove(0);
            let hi: u32 = as_int(&args.remove(0))?.try_into().unwrap();
            let lo: u32 = as_int(&args.remove(0))?.try_into().unwrap();
            let val = args.remove(0);
            match (base, val) {
                (Val::Bits(b), Val::Bits(v)) => Some(Val::Bits(b.update_subrange(lo, &v))),
                (base, val) => {
                    let base_expr = to_bv(base).unwrap();
                    let val_expr = to_bv(val).unwrap();
                    let w = base_expr.width();
                    let result = if lo == 0 && hi == w - 1 {
                        val_expr
                    } else if lo == 0 {
                        let high = BvExpr::extract(w - 1, hi + 1, base_expr);
                        BvExpr::concat(vec![high, val_expr])
                    } else if hi == w - 1 {
                        let low = BvExpr::extract(lo - 1, 0, base_expr);
                        BvExpr::concat(vec![val_expr, low])
                    } else {
                        let high = BvExpr::extract(w - 1, hi + 1, base_expr.clone());
                        let low = BvExpr::extract(lo - 1, 0, base_expr);
                        BvExpr::concat(vec![high, val_expr, low])
                    };
                    Some(sym_bv(result))
                }
            }
        }
        "vector_access" => {
            let (a, b) = arg2!();
            let idx: u32 = as_int(&b)?.try_into().unwrap();
            match a {
                Val::Bits(bv) => Some(Val::Bits(Bv::from_bool(bv.bit(idx)))),
                Val::Vec(v) => Some(v[idx as usize].clone()),
                Val::SymBv(e) => Some(sym_bv(BvExpr::extract(idx, idx, e))),
                a => panic!("vector_access: unexpected args: {:?} {:?}", a, idx),
            }
        }
        "vector_update" => {
            let vec = args.remove(0);
            let idx: usize = as_int(&args.remove(0))?.try_into().unwrap();
            let val = args.remove(0);
            match vec {
                Val::Vec(mut v) => { v[idx] = val; Some(Val::Vec(v)) }
                v => panic!("vector_update on non-Vec: {:?}", v),
            }
        }

        "shiftl" => {
            let (a, b) = arg2!();
            let bv = a.as_bits()?;
            let n: u32 = as_int(&b)?.try_into().unwrap();
            Some(Val::Bits(bv.shift_left(n)))
        }
        "shiftr" => {
            let (a, b) = arg2!();
            let bv = a.as_bits()?;
            let n: u32 = as_int(&b)?.try_into().unwrap();
            Some(Val::Bits(bv.shift_right(n)))
        }
        "arith_shiftr" => {
            let (a, b) = arg2!();
            let bv = a.as_bits()?;
            let n: u32 = as_int(&b)?.try_into().unwrap();
            Some(Val::Bits(bv.arith_shift_right(n)))
        }

        "optimistic_assert" | "pessimistic_assert" | "assume" => Some(Val::Unit),
        "print_endline" | "print" | "prerr" | "prerr_endline" | "print_string" | "prerr_string"
        | "print_int" | "prerr_int" | "print_bits" | "prerr_bits" => Some(Val::Unit),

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

        "platform_read_mem" | "platform_write_mem" | "platform_read_mem_ifetch"
        | "platform_read_mem_exclusive" | "platform_write_mem_exclusive"
        | "branch_announce" | "address_announce"
        | "read_register_from_vector" | "write_register_from_vector"
        | "mark_register" | "mark_register_pair" => Some(Val::Unit),

        _ => panic!("unimplemented builtin: {}", name),
    }
}

/// Handle isla-lib internal primitives (interned Name constants, not extern strings).
pub fn eval_internal(fn_name: isla_lib::ir::Name, mut args: Vec<Val>) -> Option<Val> {
    use isla_lib::ir::{BITVECTOR_UPDATE, INTERNAL_VECTOR_INIT, INTERNAL_VECTOR_UPDATE, SAIL_ASSERT};
    if fn_name == SAIL_ASSERT {
        return Some(Val::Unit);
    }
    if fn_name == BITVECTOR_UPDATE {
        let bv = args.remove(0);
        let idx: u32 = as_int(&args.remove(0))?.try_into().unwrap();
        let bit = args.remove(0);
        match (bv, bit) {
            (Val::Bits(mut b), Val::Bits(v)) if v.width() == 1 => {
                b.set_bit(idx, v.bit(0));
                Some(Val::Bits(b))
            }
            (bv, bit) if matches!(&bv, Val::Bits(_) | Val::SymBv(_)) => {
                let bv_expr = to_bv(bv).unwrap();
                let w = bv_expr.width();
                let bit_bv = to_bv(bit).unwrap_or_else(|| panic!("bitvector_update: bit is not a bv"));
                let result = if idx == 0 && w == 1 {
                    bit_bv
                } else if idx == 0 {
                    let hi = BvExpr::extract(w - 1, 1, bv_expr);
                    BvExpr::concat(vec![hi, bit_bv])
                } else if idx == w - 1 {
                    let lo = BvExpr::extract(idx - 1, 0, bv_expr);
                    BvExpr::concat(vec![bit_bv, lo])
                } else {
                    let hi = BvExpr::extract(w - 1, idx + 1, bv_expr.clone());
                    let lo = BvExpr::extract(idx - 1, 0, bv_expr);
                    BvExpr::concat(vec![hi, bit_bv, lo])
                };
                Some(sym_bv(result))
            }
            (bv, bit) => panic!("bitvector_update: unexpected args: {:?} {:?}", bv, bit),
        }
    } else if fn_name == INTERNAL_VECTOR_INIT {
        let n: usize = as_int(&args.remove(0))?.try_into().unwrap();
        Some(Val::Vec(vec![Val::Unit; n]))
    } else if fn_name == INTERNAL_VECTOR_UPDATE {
        let vec = args.remove(0);
        let idx: usize = as_int(&args.remove(0))?.try_into().unwrap();
        let val = args.remove(0);
        match vec {
            Val::Vec(mut v) => { v[idx] = val; Some(Val::Vec(v)) }
            _ => panic!("internal_vector_update on non-Vec: {:?}", vec),
        }
    } else {
        None
    }
}

fn binop_bits_or_sym<F>(mut args: Vec<Val>, f: F, sym_op: BvOp) -> Option<Val>
where F: Fn(&Bv, &Bv) -> Bv {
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

fn as_int(v: &Val) -> Option<&BigInt> {
    match v {
        Val::Int(n) => Some(n),
        _ => None,
    }
}

fn int_arith_or_sym<F, G>(a: Val, b: Val, concrete: F, symbolic: G) -> Option<Val>
where F: Fn(&BigInt, &BigInt) -> BigInt, G: Fn(IntExpr, IntExpr) -> IntExpr {
    match (as_int(&a), as_int(&b)) {
        (Some(x), Some(y)) => Some(Val::Int(concrete(x, y))),
        _ => {
            let ea = to_int_expr(a.clone()).unwrap_or_else(|| panic!("int_arith: not an integer: {:?}", a));
            let eb = to_int_expr(b.clone()).unwrap_or_else(|| panic!("int_arith: not an integer: {:?}", b));
            Some(sym_int(symbolic(ea, eb)))
        }
    }
}

fn int_cmp_or_sym<F>(a: Val, b: Val, concrete: F, sym_op: CmpOp) -> Option<Val>
where F: Fn(&BigInt, &BigInt) -> bool {
    match (as_int(&a), as_int(&b)) {
        (Some(x), Some(y)) => Some(bool_val(concrete(x, y))),
        _ => {
            let ea = to_int_expr(a.clone()).unwrap_or_else(|| panic!("int_cmp: not an integer: {:?}", a));
            let eb = to_int_expr(b.clone()).unwrap_or_else(|| panic!("int_cmp: not an integer: {:?}", b));
            Some(sym_bv(BvExpr::int_cmp(sym_op, ea, eb)))
        }
    }
}
