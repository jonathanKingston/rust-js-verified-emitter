pub fn pair(a: &str, b: &str) -> Vec<String> {
    let mut out = Vec::new();
    out.push(String::from(a));
    out.push(String::from(b));
    out
}

pub fn repeat(a: &str) -> Vec<String> {
    let mut out = Vec::new();
    out.push(String::from(a));
    out.push(String::from(a));
    out
}

pub fn reordered(a: &str, b: &str, c: &str) -> Vec<String> {
    let mut out = Vec::new();
    out.push(String::from(b));
    out.push(String::from(a));
    out.push(String::from(c));
    out.push(String::from(b));
    out
}

pub fn keep_word(value: u32) -> u32 {
    value
}

#[cfg(native_oracle)]
fn main() {
    let bytes = |v: Vec<String>| v.into_iter().map(String::into_bytes).collect::<Vec<_>>();
    for (a, b, c) in [
        ("", "", ""),
        ("a", "b", "c"),
        ("é", "e\u{301}", "💚"),
        ("a\0b", "x", ""),
        ("日", "🌳", "\u{10ffff}"),
        ("one", "one", "two"),
    ] {
        println!(
            "[{:?},{:?},{:?},{:?}]",
            [a.as_bytes(), b.as_bytes(), c.as_bytes()],
            bytes(pair(a, b)),
            bytes(repeat(a)),
            bytes(reordered(a, b, c))
        );
    }
}
