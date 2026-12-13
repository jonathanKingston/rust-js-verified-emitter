pub struct Msg {
    pub name: String,
}
pub struct Pair {
    pub before: String,
    pub title: String,
}
pub fn set(st: &mut Msg, n: &str) {
    st.name = String::from(n)
}
pub fn update(st: &mut Pair, n: &str) {
    st.title = String::from(n)
}
#[cfg(native_oracle)]
fn main() {
    let texts = [
        "",
        "é",
        "🦀",
        "東京",
        "a\0b",
        "e\u{301}",
        "\"\\\n",
        "\u{10ffff}",
    ];
    let encode = |s: &str| {
        s.as_bytes()
            .iter()
            .map(|n| format!("{n:02x}"))
            .collect::<String>()
    };
    for old in texts {
        for new in texts {
            let mut s = Msg {
                name: String::from(old),
            };
            let mut q = Pair {
                before: String::from(old),
                title: String::from(old),
            };
            set(&mut s, new);
            update(&mut q, new);
            println!(
                "[\"{}\",\"{}\",\"{}\",\"{}\",\"{}\"]",
                encode(old),
                encode(new),
                encode(&s.name),
                encode(&q.before),
                encode(&q.title)
            );
        }
    }
}
