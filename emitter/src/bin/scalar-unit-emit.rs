//! Compile either scalar frontend into a complete AST-built ES module.
use std::{env, fs, path::Path};
fn run() -> Result<(), Box<dyn std::error::Error>> {
    let [frontend, input, manifest, output]: [String; 4] = env::args()
        .skip(1)
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| "usage: scalar-unit-emit llbc|aeneas INPUT MANIFEST.json OUTPUT.mjs")?;
    let unit =
        llbc_emit_js::compilation::compile(&frontend, &fs::read(input)?, &fs::read(manifest)?)?;
    let module = backend_js::lower_unit(&unit)?;
    let declarations = llbc_emit_js::declarations::emit(&unit)?;
    fs::write(&output, module.source())?;
    fs::write(Path::new(&output).with_extension("d.mts"), declarations)?;
    Ok(())
}
fn main() {
    if let Err(error) = run() {
        eprintln!("scalar unit refused: {error}");
        std::process::exit(1)
    }
}
