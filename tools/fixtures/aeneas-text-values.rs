// Three programs from the independent public-interface survey. The broader
// returned_views.rs fixture also contains Pattern operations outside this test.
pub fn trimmed(s: &str) -> String {
    String::from(s.trim())
}

pub fn trimmed_empty(s: &str) -> bool {
    s.trim().is_empty()
}

fn helper(v: &str) -> bool {
    v.is_empty()
}

pub fn see(v: &str) -> bool {
    helper(v)
}

#[cfg(native_oracle)]
fn main() {
    for x in [
        "",
        "\0",
        "é",
        "a\u{301}",
        "😀日",
        "  ",
        "  a  ",
        "\u{85}\u{feff}\u{85}",
        "\u{2007}",
        "\u{a0}x \t",
        "\u{2028}x\u{2029}",
        "\u{180e}",
        "\u{10ffff}",
    ] {
        println!(
            "[{:?},{:?},{},{}]",
            x.as_bytes(),
            trimmed(x).as_bytes(),
            trimmed_empty(x),
            see(x)
        );
    }
}
