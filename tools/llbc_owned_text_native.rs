#[allow(dead_code)]
#[path = "llbc_owned_text_fixture.rs"]
mod fixture;

fn main() {
    print!("{}", fixture::make());
}
