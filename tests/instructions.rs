use jib2smt::{Engine, IrData, RunResult};

fn engine() -> (IrData, impl FnOnce(&mut IrData) -> Engine<'_>) {
    let ir = IrData::load(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../sail-arm/arm-v9.4-a/ir/armv9.ir"
    ));
    let config = concat!(env!("CARGO_MANIFEST_DIR"), "/../check_arm/armv9p4.toml");
    (ir, move |ir: &mut IrData| Engine::new(ir, config))
}

#[test]
fn fabd_asisdsamefp16_only() {
    let (mut ir, make_engine) = engine();
    let mut engine = make_engine(&mut ir);
    let result =
        engine.run("FABD_asisdsamefp16_only\t0 1 1 1 1 1 1 0 1 1 0 Rm:5 0 0 0 1 0 1 Rn:5 Rd:5");
    assert!(
        matches!(result, RunResult::Ok(_)),
        "expected successful execution, got timeout",
    );
}

#[test]
fn frsqrte() {
    let (mut ir, make_engine) = engine();
    let mut engine = make_engine(&mut ir);
    let _result = engine
        .run("FRSQRTE_asisdmiscfp16_R\t0 1 1 1 1 1 1 0 1 1 1 1 1 0 0 1 1 1 0 1 1 0 Rn:5 Rd:5");
}
