pub fn empty_words() -> Vec<String> {
    Vec::new()
}

pub fn move_word(value: String) -> Vec<String> {
    let mut words = Vec::new();
    words.push(value);
    words
}

pub fn keep_word(x: u32) -> u32 {
    x
}

#[cfg(native_oracle)]
fn main() {
    assert!(empty_words().is_empty());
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
        let result = move_word(String::from(text));
        println!(
            "[{:?},{},{:?}]",
            text.as_bytes(),
            result.len(),
            result[0].as_bytes()
        );
    }
}
