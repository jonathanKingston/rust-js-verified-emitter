pub fn empty(x: &str) -> bool {
    x.is_empty()
}
#[cfg(not(only_empty))]
pub fn own(x: String) -> String {
    x
}
#[cfg(not(only_empty))]
pub fn copy(x: &str) -> String {
    String::from(x)
}

#[cfg(native_oracle)]
fn main() {
    for value in [
        "",
        " ",
        "\0",
        "\n",
        "\r\n",
        "a\u{301}",
        "é",
        "🇬🇧",
        "🚴🏽",
        "अ",
        "a\0b",
        "\u{10ffff}",
    ] {
        assert_eq!(empty(value), value.is_empty());
        assert_eq!(own(value.to_owned()), value);
        assert_eq!(copy(value), value);
        let bytes = value.as_bytes();
        println!("[{bytes:?},{}]", empty(value));
    }
}
