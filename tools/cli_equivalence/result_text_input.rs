pub fn present(x: Result<String, u32>) -> u32 {
    match x {
        Ok(_) => 1,
        Err(n) => n,
    }
}

pub fn missing(x: Result<u32, String>) -> u32 {
    match x {
        Ok(n) => n,
        Err(_) => 42,
    }
}

#[cfg(native_oracle)]
fn main() {
    for n in [0, 1, 42, 1 << 31, u32::MAX] {
        for text in ["", "a", "🦀", "e\u{301}", "\0"] {
            println!(
                "[{n},{},{},{},{}]",
                present(Ok(text.into())),
                present(Err(n)),
                missing(Ok(n)),
                missing(Err(text.into()))
            );
        }
    }
}
