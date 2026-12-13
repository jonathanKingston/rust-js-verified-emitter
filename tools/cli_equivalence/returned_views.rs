#[cfg(not(only_change))]
pub fn pass(x: &str) -> &str {
    x
}
#[cfg(not(only_change))]
pub fn norm(x: &str) -> &str {
    x.trim()
}
pub fn change(x: &str) -> String {
    x.replace("old", "new")
}
#[cfg(not(only_change))]
pub fn insert(x: &str) -> String {
    x.replace("", "🍂")
}
#[cfg(not(only_change))]
pub fn dollar(x: &str) -> String {
    x.replace("é", "$&\0")
}

#[cfg(trim_consumers)]
pub fn trimmed(x: &str) -> String {
    String::from(x.trim())
}

#[cfg(trim_consumers)]
pub fn trimmed_empty(x: &str) -> bool {
    x.trim().is_empty()
}

#[cfg(text_forward)]
fn empty_leaf(x: &str) -> bool {
    x.is_empty()
}

#[cfg(text_forward)]
fn blank_leaf(x: &str) -> bool {
    x.trim().is_empty()
}

#[cfg(text_forward)]
pub fn forwarded(x: &str) -> bool {
    empty_leaf(x)
}

#[cfg(text_forward)]
pub fn forwarded_again(x: &str) -> bool {
    empty_leaf(x)
}

#[cfg(text_forward)]
pub fn forwarded_blank(x: &str) -> bool {
    blank_leaf(x)
}

#[cfg(native_oracle)]
fn main() {
    for x in [
        "",
        " ",
        "\u{85}\u{3000}\t\n",
        "\u{feff}",
        "\u{a0}a b\u{205f}",
        "\u{85}old\u{85}",
        "\u{feff}old\u{feff}",
        "\0",
        "\nold\r\n",
        "\u{200b}",
        "éé",
        "a\u{301}old🍂",
        "🚴🏽",
        " oldold old ",
        "$&é\0",
        "a\0b",
        "\u{10ffff}",
        "\u{3000}old🍂\u{2000}",
        "\tअ旧\n",
    ] {
        let results = [
            pass(x).to_owned(),
            norm(x).to_owned(),
            change(x),
            insert(x),
            dollar(x),
            #[cfg(trim_consumers)]
            trimmed(x),
            #[cfg(trim_consumers)]
            trimmed_empty(x).to_string(),
            #[cfg(text_forward)]
            forwarded(x).to_string(),
            #[cfg(text_forward)]
            forwarded_again(x).to_string(),
            #[cfg(text_forward)]
            forwarded_blank(x).to_string(),
        ];
        println!("{:?}", results.map(|s| s.into_bytes()));
    }
}
