#![allow(dead_code)]

fn consume(_: &'static str, value: u32) -> u32 {
    value
}

pub fn run(which: bool) -> u32 {
    let text = if which { "a\0\"\\\né😀" } else { "" };
    consume(text, 42)
}
