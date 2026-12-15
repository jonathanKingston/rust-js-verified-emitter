mod emitter;
mod enum_bindings;
mod llbc;
#[allow(dead_code)] // The legacy executable never activates planned source storage.
mod llbc_storage_plan;
mod mono_llbc;
mod monomorphise;
mod option_bindings;
mod scalar_bindings;
mod scalar_core;
mod shared_cli;

use std::{env, fs, path::Path, process::ExitCode};

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if let [flag, rest @ ..] = args.as_slice()
        && flag == "--shared"
    {
        return shared_cli::run(rest);
    }
    let [input, output, bindings]: [_; 3] = args
        .try_into()
        .map_err(|_| "usage: llbc-emit-js INPUT.llbc OUTPUT.mjs BINDINGS.json".to_owned())?;
    let input = Path::new(&input);
    let output = Path::new(&output);
    let bindings = Path::new(&bindings);
    let read = |path: &Path| fs::read(path).map_err(|err| format!("{}: {err}", path.display()));
    let mut source: serde_json::Value =
        serde_json::from_slice(&read(input)?).map_err(|err| format!("LLBC JSON: {err}"))?;
    let config: serde_json::Value =
        serde_json::from_slice(&read(bindings)?).map_err(|err| format!("bindings JSON: {err}"))?;
    let (js, declarations) = if config.get("monomorphic").is_some() {
        mono_llbc::emit(&source, &config)?
    } else {
        monomorphise::run(&mut source["translated"])?;
        let source = serde_json::from_value(source).map_err(|err| format!("LLBC JSON: {err}"))?;
        let bindings =
            serde_json::from_value(config).map_err(|err| format!("bindings JSON: {err}"))?;
        emitter::emit(source, bindings)?
    };
    fs::write(output, js).map_err(|err| format!("{}: {err}", output.display()))?;
    let typings = output.with_extension("d.mts");
    fs::write(&typings, declarations).map_err(|err| format!("{}: {err}", typings.display()))
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("LLBC emission failed: {error}");
            ExitCode::FAILURE
        }
    }
}
