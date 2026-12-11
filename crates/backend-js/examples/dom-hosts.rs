//! Print the Core module for the DOM-shaped host fixture.
#[path = "../../core-ir/tests/support/hosts.rs"]
mod fixtures;
fn main() {
    let unit = fixtures::unit(core_ir::PointerWidth::Bits64).unwrap();
    let imports: Vec<_> = [
        (fixtures::FIRST_CHILD, "dom_first_child"),
        (fixtures::APPEND, "dom_append"),
        (fixtures::IS_CONNECTED, "dom_is_connected"),
    ]
    .into_iter()
    .map(|(capability, exported_name)| backend_js::HostImport {
        capability,
        specifier: fixtures::MODULE,
        exported_name,
    })
    .collect();
    let module = backend_js::lower_unit_with_host_imports(&unit, &imports).unwrap();
    print!("{}", module.source());
}
