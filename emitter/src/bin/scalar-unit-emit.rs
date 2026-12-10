//! Compile either scalar frontend into a complete AST-built ES module.
use std::{env, fs, path::Path};
fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().skip(1).collect();
    let usage = "usage: scalar-unit-emit llbc|aeneas INPUT MANIFEST.json OUTPUT.mjs [--host-bindings BINDINGS.json]";
    let [frontend, input, manifest, output, options @ ..] = args.as_slice() else {
        return Err(usage.into());
    };
    let input = fs::read(input)?;
    let manifest = fs::read(manifest)?;
    let (unit, mappings) = match options {
        [] => (
            llbc_emit_js::compilation::compile(frontend, &input, &manifest)?,
            vec![],
        ),
        [flag, bindings] if frontend == "llbc" && flag == "--host-bindings" => {
            llbc_emit_js::compilation::compile_hosted_llbc(&input, &manifest, &fs::read(bindings)?)?
        }
        _ => return Err(usage.into()),
    };
    let imports = mappings
        .iter()
        .map(|mapping| backend_js::HostImport {
            capability: mapping.capability,
            specifier: &mapping.specifier,
            exported_name: &mapping.exported_name,
        })
        .collect::<Vec<_>>();
    let module = backend_js::lower_unit_with_host_imports(&unit, &imports)?;
    let declarations = llbc_emit_js::declarations::emit(&unit)?;
    fs::write(output, module.source())?;
    fs::write(Path::new(&output).with_extension("d.mts"), declarations)?;
    Ok(())
}
fn main() {
    if let Err(error) = run() {
        eprintln!("scalar unit refused: {error}");
        std::process::exit(1)
    }
}
