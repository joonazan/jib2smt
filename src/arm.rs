use std::collections::HashMap;

use isla_lib::ir::*;
use isla_lib::zencode;

use crate::val::{BigInt, Bv, BvExpr, Val, bv_false};
use crate::{Env, RegWidth, run_concrete};

pub(crate) fn reg_families() -> Vec<(&'static str, &'static str, Option<&'static str>, RegWidth, u32)> {
    vec![
        ("X",  "X_read",  Some("X_set"),  RegWidth::Dynamic,    31),
        ("V",  "V_read",  Some("V_set"),  RegWidth::Dynamic,    32),
        ("Q",  "Q_read",  Some("Q_set"),  RegWidth::Fixed(128), 32),
        ("D",  "D_read",  Some("D_set"),  RegWidth::Fixed(64),  32),
        ("S",  "S_read",  Some("S_set"),  RegWidth::Fixed(32),  32),
        ("R",  "R_read",  Some("R_set"),  RegWidth::Fixed(32),  16),
        ("Z",  "Z_read",  Some("Z_set"),  RegWidth::Dynamic,    32),
        ("P",  "P_read",  Some("P_set"),  RegWidth::Dynamic,    16),
        ("SP", "SP_read", Some("SP_set"), RegWidth::Fixed(64),  1),
        ("PC", "PC_read", None,           RegWidth::Fixed(64),  1),
    ]
}

pub fn execute_fn() -> &'static str {
    "__DecodeA64"
}

pub fn execute_args(opcode: Val) -> Vec<Val> {
    vec![
        Val::Bits(Bv::from_u64(0x400000, 64)), // PC
        opcode,
    ]
}

/// Initialize ARM-specific registers: PSTATE, FeatureImpl, SEE, and run InitFeatureImpl.
pub(crate) fn init_registers(env: &mut Env, symtab: &Symtab, ctx: &crate::Ctx) {
    env.insert(symtab.lookup(&zencode::encode("SEE")), Val::Int(BigInt::from(-1)));

    // FeatureImpl: 259-element bool vector, populated by InitFeatureImpl
    let feature_impl_name = symtab.lookup(&zencode::encode("FeatureImpl"));
    env.insert(feature_impl_name, Val::Vec(vec![Val::Bits(bv_false()); 259]));

    // PSTATE: symbolic condition flags, concrete defaults for everything else
    let mut pstate = HashMap::new();
    let sym1 = |name: &str| Val::SymBv(BvExpr::Var(name.to_string(), 1));
    let bv1_zero = Val::Bits(Bv::zeros(1));
    pstate.insert(symtab.lookup("zN"), sym1("PSTATE_N"));
    pstate.insert(symtab.lookup("zZ"), sym1("PSTATE_Z"));
    pstate.insert(symtab.lookup("zC"), sym1("PSTATE_C"));
    pstate.insert(symtab.lookup("zV"), sym1("PSTATE_V"));
    for field in ["zA", "zALLINT", "zD", "zDIT", "zE", "zEXLOCK", "zF",
                   "zI", "zIL", "zJ", "znRW", "zPAN", "zPM", "zPPEND", "zQ",
                   "zSM", "zSP", "zSS", "zSSBS", "zT", "zTCO", "zUAO", "zZA"] {
        pstate.insert(symtab.lookup(field), bv1_zero.clone());
    }
    pstate.insert(symtab.lookup("zBTYPE"), Val::Bits(Bv::zeros(2)));
    pstate.insert(symtab.lookup("zEL"), Val::Bits(Bv::zeros(2)));
    pstate.insert(symtab.lookup("zGE"), Val::Bits(Bv::zeros(4)));
    pstate.insert(symtab.lookup("zIT"), Val::Bits(Bv::zeros(8)));
    pstate.insert(symtab.lookup("zM"), Val::Bits(Bv::zeros(5)));
    env.insert(symtab.lookup(&zencode::encode("PSTATE")), Val::Struct(pstate));

    // FPCR: all zeros = round-to-nearest-even, no flush-to-zero, no traps.
    // TODO: make symbolic once ITE merging avoids branch explosion
    let mut fpcr = HashMap::new();
    fpcr.insert(symtab.lookup("zbits"), Val::Bits(Bv::zeros(64)));
    env.insert(symtab.lookup(&zencode::encode("FPCR")), Val::Struct(fpcr));

    // Run InitFeatureImpl to populate FeatureImpl from FEAT_*_IMPLEMENTED registers
    let init_features = symtab.lookup(&zencode::encode("InitFeatureImpl"));
    let (_, init_body) = ctx.functions.get(&init_features).unwrap();
    *env = run_concrete(init_body, env.clone(), ctx);
}
