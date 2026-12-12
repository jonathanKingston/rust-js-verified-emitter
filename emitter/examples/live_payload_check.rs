//! Focused LLBC test harness. No production or scalar CLI selection.
use llbc_emit_js::compilation::payloads::compile_live;
use std::{env, fs, io::Write, path::Path, process::ExitCode};

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let [source, manifest, out]: [_; 3] = env::args_os()
        .skip(1)
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| "usage: live_payload_check INPUT.llbc MANIFEST OUTPUT.mjs")?;
    let unit = compile_live(&fs::read(source)?, &fs::read(manifest)?)?;
    let js = unit.emit()?;
    let declarations = unit.declarations()?;
    let out = Path::new(&out);
    let types = out.with_extension("d.mts");
    let mut module = fs::File::create_new(out)?;
    let mut ts = match fs::File::create_new(&types) {
        Ok(ts) => ts,
        Err(error) => {
            fs::remove_file(out)?;
            return Err(error.into());
        }
    };
    if let Err(e) = module
        .write_all(js.as_bytes())
        .and_then(|_| ts.write_all(declarations.as_bytes()))
    {
        fs::remove_file(out)?;
        fs::remove_file(types)?;
        return Err(e.into());
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("live payload check: {error}");
            ExitCode::FAILURE
        }
    }
}
