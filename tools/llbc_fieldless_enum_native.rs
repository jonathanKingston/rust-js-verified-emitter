#[allow(dead_code)]
#[path = "llbc_fieldless_enum_fixture.rs"]
mod fixture;

fn main() {
    let mode = std::env::args().nth(1);
    if mode.as_deref() == Some("method") {
        println!(
            "{} {} {}",
            fixture::owned_method(0),
            fixture::owned_method(1),
            fixture::owned_method(u32::MAX)
        );
        return;
    }
    if mode.as_deref() == Some("dispatch") {
        println!(
            "{} {} {}",
            fixture::dispatch(0),
            fixture::dispatch(1),
            fixture::dispatch(u32::MAX)
        );
        return;
    }
    if mode.as_deref() == Some("owned") {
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
