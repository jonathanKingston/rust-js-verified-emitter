#[path = "../../llbc_owned_text_fixture.rs"]
mod fixture;
fn main() {
    let mut first = fixture::into_record();
    first.title.clear();
    assert!(first.title.is_empty());
    let second = fixture::into_record();
    assert_eq!(second.title, fixture::make());
    print!("{}", second.title);
}
