//! Opt-in shared-only commands. Each import is the same adapter
//! linked against one of the existing Cargo feature configurations.
use std::{env, ffi::OsString, fs, path::Path, process::ExitCode};

fn run(args: &[OsString]) -> Result<(), String> {
    if cfg!(reviewed) && args.len() != 3 {
        return Err("usage: llbc-emit-js-reviewed INPUT.llbc OUTPUT.mjs BINDINGS.json".into());
    }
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
    // Each linked crate owns its own Mode type.
    macro_rules! emit {
        ($profile:ident) => {{
            use $profile::Mode;
            let mode = if cfg!(reviewed) {
                Mode::Reviewed
            } else if cfg!(standalone) {
                Mode::Standalone
            } else {
                Mode::Explicit
            };
            $profile::run_with(args, Some(&bytes), mode)
        }};
    }
    if flags.compact_locals {
        emit!(control)
    } else if flags.readable_locals {
        emit!(dispatch)
    } else {
        emit!(ordinary)
    }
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
