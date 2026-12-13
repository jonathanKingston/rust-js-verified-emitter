pub fn owned(input: String, keep: bool) -> Result<String, u32> {
    if keep { Ok(input) } else { Err(9) }
}
pub fn owned_reverse(fail: bool, input: String) -> Result<String, u32> {
    if fail { Err(4294967295) } else { Ok(input) }
}
pub fn borrowed(input: &str, keep: bool) -> Option<String> {
    if keep {
        Some(String::from(input))
    } else {
        None
    }
}
pub fn borrowed_reverse(fail: bool, input: &str) -> Option<String> {
    if fail {
        None
    } else {
        Some(String::from(input))
    }
}
pub fn number(x: u32) -> u32 {
    x
}

#[cfg(native_oracle)]
fn main() {
    fn result(v: Result<String, u32>) -> String {
        match v {
            Ok(s) => format!("{{\"ok\":{:?}}}", s.as_bytes()),
            Err(e) => format!("{{\"err\":{e}}}"),
        }
    }
    fn option(v: Option<String>) -> String {
        match v {
            Some(s) => format!("{{\"value\":{:?}}}", s.as_bytes()),
            None => String::from("null"),
        }
    }
    for s in [
        "",
        "a\0b",
        "💚",
        "é",
        "e\u{301}",
        "abc",
        "日本語",
        "\"\\\n\u{10ffff}",
    ] {
        for b in [true, false] {
            println!(
                "[{:?},{},{},{},{},{}]",
                s.as_bytes(),
                b,
                result(owned(String::from(s), b)),
                result(owned_reverse(b, String::from(s))),
                option(borrowed(s, b)),
                option(borrowed_reverse(b, s))
            );
        }
    }
}
