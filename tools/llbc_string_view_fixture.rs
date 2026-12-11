pub struct Saved {
    pub title: String,
}
unsafe extern "Rust" {
    pub safe fn open_saved(key: &str) -> Option<Saved>;
}
pub fn restore_title() -> String {
    match open_saved("text-view") {
        Some(saved) => String::from(&*saved.title.as_str()),
        None => String::from("fallback"),
    }
}
