#[path = "llbc_vec_ctor_owned_fixture.rs"]
mod fixture;

fn main() {
    for tag in std::env::args().skip(1) {
        let value = fixture::make_output(tag.parse().expect("expected u32 fixture argument"));
        assert!(value.numbers.is_empty() && value.owned.values.is_empty());
        println!(
            r#"{{"numbers":[],"owned":{{"tag":{},"values":[]}}}}"#,
            value.owned.tag
        );
    }
}
