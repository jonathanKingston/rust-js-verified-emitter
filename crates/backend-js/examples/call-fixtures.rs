//! Test/example driver only: emit a closed Core call fixture through Oxc.
use core_ir::{Boundary, CompilationUnit, Export, FunctionId, PointerWidth};
#[path = "../../core-ir/tests/support/calls.rs"]
mod fixtures;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let case = std::env::args().nth(1).ok_or("expected fixture name")?;
    let (functions, names) = match case.as_str() {
        "chain" => (fixtures::chain(), vec![("run", 0)]),
        "triangular" => (fixtures::triangular(), vec![("run", 0)]),
        "parity" => (fixtures::parity(), vec![("even", 0), ("odd", 1)]),
        "endless" => (fixtures::endless(), vec![("run", 0)]),
        "usize" => (fixtures::usize_call(), vec![("run", 0)]),
        _ => return Err("unknown call fixture".into()),
    };
    let exports = names
        .into_iter()
        .map(|(name, index)| Export {
            name: name.into(),
            function: FunctionId(index),
        })
        .collect();
    let unit = CompilationUnit::validate(
        functions,
        exports,
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
    )?;
    print!("{}", backend_js::lower_unit(&unit)?.source());
    Ok(())
}
