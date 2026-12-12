//! Opt-in shared-only commands. Each import is the same adapter
//! linked against one of the existing Cargo feature configurations.
use std::{env, ffi::OsString, fs, path::Path, process::ExitCode};

fn run(args: &[OsString]) -> Result<(), String> {
    if cfg!(standalone) && args.len() != 3 {
        return Err("usage: llbc-emit-js-standalone INPUT.llbc OUTPUT.mjs BINDINGS.json".into());
    }
    let Some(config) = args.get(2) else {
        return Err(
            "usage: llbc-emit-js-shared INPUT.llbc OUTPUT.mjs BINDINGS.json [OPTIONS]".into(),
        );
    };
    let path = Path::new(config);
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    // One read, one decision. The chosen implementation validates the full
    // request against exactly those bytes. No retry on any error.
    let flags = ordinary::parse(&bytes)?;
    let emit = if flags.compact_locals {
        control::run_with
    } else if flags.readable_locals {
        dispatch::run_with
    } else {
        ordinary::run_with
    };
    emit(args, Some(&bytes), cfg!(standalone))
}

fn main() -> ExitCode {
    match run(&env::args_os().skip(1).collect::<Vec<_>>()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("LLBC emission failed: {error}");
            ExitCode::FAILURE
        }
    }
}
