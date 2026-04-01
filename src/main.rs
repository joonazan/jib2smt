use jib2smt::{Engine, IrData, RunResult};
use std::env;
use std::io::{self, BufRead};

fn main() {
    let args: Vec<String> = env::args().collect();
    assert!(
        args.len() >= 3,
        "Usage: jib2smt <ir-file> <config.toml> < encodings"
    );

    eprintln!("Loading IR...");
    let mut ir = IrData::load(&args[1]);
    eprintln!("Loading config...");
    let mut engine = Engine::new(&mut ir, &args[2]);

    for line in io::stdin().lock().lines() {
        let line = line.expect("failed to read stdin");
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let instr_name = line.split_once('\t').map(|(n, _)| n).unwrap_or(line);
        match engine.run(line) {
            RunResult::Ok(paths) => eprintln!("{}: {} path(s)", instr_name, paths),
            RunResult::Timeout => eprintln!("TIMEOUT: {}", instr_name),
        }
    }
}
