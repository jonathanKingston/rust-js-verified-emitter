//! Diagnostic Core fixture, not source frontend record admission.
#[path = "../../crates/core-ir/tests/support/records.rs"]
mod fixture;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let output = std::env::args()
        .nth(1)
        .ok_or("usage: record-fixture OUTPUT.mjs")?;
    let unit = fixture::unit();
    let module = backend_js::lower_unit(&unit)?;
    std::fs::write(&output, module.source())?;
    std::fs::write(
        std::path::Path::new(&output).with_extension("d.mts"),
        llbc_emit_js::declarations::emit(&unit)?,
    )?;
    Ok(())
}
