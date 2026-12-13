pub fn collect_word(value: &str) -> Vec<String> {
    let mut words = Vec::new();
    words.push(String::from(value));
    words
}

pub fn keep_word(x: u32) -> u32 {
    x
}

#[cfg(native_oracle)]
fn main() {
    for text in [
        "",
        "abc",
        "a\0b",
        "é",
        "e\u{301}",
        "💚",
        "測試\n\"\\",
        "\u{10ffff}",
    ] {
        let result = collect_word(text);
        println!(
            "[{:?},{},{:?}]",
            text.as_bytes(),
            result.len(),
            result[0].as_bytes()
        );
    }
}
