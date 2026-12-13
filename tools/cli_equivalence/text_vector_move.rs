pub fn send(words: Vec<String>) -> Vec<String> {
    words
}

pub fn make(value: &str) -> Vec<String> {
    let mut out = Vec::new();
    out.push(String::from(value));
    out
}

pub fn number(n: u32) -> u32 {
    n
}

#[cfg(native_oracle)]
fn main() {
    for words in [
        vec![],
        vec![""],
        vec!["a\0b", "é"],
        vec!["e\u{301}", "日本語", "💚"],
        vec!["a", "a", "a"],
    ] {
        let input = words.into_iter().map(String::from).collect::<Vec<_>>();
        let before = input
            .iter()
            .map(|s| s.as_bytes().to_vec())
            .collect::<Vec<_>>();
        let after = send(input)
            .into_iter()
            .map(String::into_bytes)
            .collect::<Vec<_>>();
        println!("[{:?},{:?}]", before, after);
    }
}
