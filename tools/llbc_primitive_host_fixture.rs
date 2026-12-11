unsafe extern "Rust" {
    safe fn dom_text_eq(left: &str, right: &str) -> bool;
}
pub fn matches() -> bool {
    dom_text_eq("todo🦀", "todo🦀")
}
pub fn differs() -> bool {
    dom_text_eq("todo🦀", "todo🍎")
}
