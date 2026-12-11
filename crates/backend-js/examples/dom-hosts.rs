//! Print the Core module for the DOM-shaped host fixture.
#[path = "../../core-ir/tests/support/hosts.rs"]
mod fixtures;
fn main() {
    let unit = fixtures::unit(core_ir::PointerWidth::Bits64).unwrap();
    print!("{}", backend_js::lower_unit(&unit).unwrap().source());
}
