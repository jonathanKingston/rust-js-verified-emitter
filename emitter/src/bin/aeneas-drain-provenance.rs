//! Check the supplemental LLBC live-effects provenance without emitting JS.
use llbc_emit_js::aeneas_drain::{SourceFiles, verify_live_provenance};
use serde_json::Value;
use std::{env, fs, path::Path, process::ExitCode};

fn read(path: &Path) -> Result<Vec<u8>, String> {
    fs::read(path).map_err(|reason| format!("reading {}: {reason}", path.display()))
}

fn check(paths: &[&Path]) -> Result<Value, String> {
    let [witness, lean, lean_object, llbc, bindings] = paths else {
        return Err("usage: aeneas-drain-provenance WITNESS LEAN OLEAN LLBC BINDINGS".into());
    };
    verify_live_provenance(
        &read(witness)?,
        SourceFiles {
            lean: &read(lean)?,
            lean_object: &read(lean_object)?,
            llbc: &read(llbc)?,
            bindings: &read(bindings)?,
        },
    )
}

fn main() -> ExitCode {
    let paths: Vec<_> = env::args_os().skip(1).collect();
    match check(&paths.iter().map(Path::new).collect::<Vec<_>>()) {
        Ok(result) => {
            println!("{result}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("Aeneas drain provenance refused: {error}");
            ExitCode::FAILURE
        }
    }
}
