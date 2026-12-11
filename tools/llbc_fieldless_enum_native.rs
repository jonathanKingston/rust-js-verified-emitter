#[allow(dead_code)]
#[path = "llbc_fieldless_enum_fixture.rs"]
mod fixture;

fn main() {
    if std::env::args().nth(1).as_deref() == Some("owned") {
        println!(
            "{} {} {}",
            fixture::owned_free(false),
            fixture::owned_free(true),
            fixture::owned_zero() as u32
        );
        return;
    }
    println!(
        "{} {} {}",
        fixture::code(false),
        fixture::code(true),
        fixture::zero()
    );
}
