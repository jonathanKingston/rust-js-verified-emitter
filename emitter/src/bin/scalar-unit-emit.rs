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
    let ty = |t| match t {
        core_ir::Type::Bool => "boolean",
        core_ir::Type::Unit => "void",
        _ => "number",
    };
    let declarations = unit
        .exports()
        .iter()
        .map(|e| {
            let f = unit.functions()[e.function.0].ir();
            let params = f
                .parameters
                .iter()
                .enumerate()
                .map(|(i, t)| format!("p{i}: {}", ty(*t)))
                .collect::<Vec<_>>()
                .join(", ");
            format!("export function {}({params}): {};\n", e.name, ty(f.result))
        })
        .collect::<String>();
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
