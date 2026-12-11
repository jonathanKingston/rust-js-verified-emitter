#[path = "llbc_primitive_host_fixture.rs"]
mod fixture;

#[unsafe(export_name = "dom_text_eq")]
pub fn checked_text(left: &str, right: &str) -> bool {
    left == right
}

fn main() {
    println!("{}", fixture::matches());
    println!("{}", fixture::differs());
}
