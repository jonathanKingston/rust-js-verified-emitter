pub fn present(s: String, keep: bool) -> Option<String> {
    if keep { Some(s) } else { None }
}
pub fn reversed(keep: bool, s: String) -> Option<String> {
    if keep { None } else { Some(s) }
}
#[cfg(native_oracle)]
fn main() {
    fn encode(x: Option<String>) -> String {
        match x {
            None => "null".to_owned(),
            Some(s) => format!(
                "\"{}\"",
                s.as_bytes()
                    .iter()
                    .map(|x| format!("{x:02x}"))
                    .collect::<String>()
            ),
        }
    }
    for s in [
        "",
        " ",
        "a",
        "\"line\"\n",
        "a\0b",
        "🎯",
        "e\u{301}",
        "é",
        "東京",
        "\u{10000}",
        "\u{10ffff}",
        "ß",
    ] {
        for keep in [false, true] {
            println!(
                "[{},{keep},{},{}]",
                encode(Some(s.into())),
                encode(present(s.into(), keep)),
                encode(reversed(keep, s.into()))
            );
        }
    }
}
