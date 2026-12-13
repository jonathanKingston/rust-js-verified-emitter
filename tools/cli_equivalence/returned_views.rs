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

#[cfg(native_oracle)]
fn main() {
    for x in [
        "",
        " ",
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
        ];
        println!("{:?}", results.map(|s| s.into_bytes()));
    }
}
