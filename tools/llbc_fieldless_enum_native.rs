#[allow(dead_code)]
#[path = "llbc_fieldless_enum_fixture.rs"]
mod fixture;

fn main() {
    println!(
        "{} {} {}",
        fixture::code(false),
        fixture::code(true),
        fixture::zero()
    );
}
