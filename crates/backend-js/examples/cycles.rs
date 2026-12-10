//! Produce the handbuilt Core fixture for browser functional checks.
#[path = "../../core-ir/tests/support/cycles.rs"]
mod fixtures;
fn main() {
    print!(
        "{}",
        backend_js::lower_unit(&fixtures::unit()).unwrap().source()
    );
}
