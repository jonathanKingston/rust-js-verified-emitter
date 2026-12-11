pub struct Entry {
    pub complete: bool,
    pub title: String,
}
pub struct Saved {
    pub version: u32,
    pub items: Vec<Entry>,
}
unsafe extern "Rust" {
    safe fn open_snapshot(key: &str) -> Option<Saved>;
}
fn selected(saved: &Saved) -> u32 {
    saved.version + 1
}
pub fn read_saved() -> u32 {
    match open_snapshot("wire-demo") {
        Some(saved) => selected(&saved),
        None => 23,
    }
}

// Retain the generated element destructor in Charon's source inventory.
pub fn preserve_element_drop(_entry: Entry) {}
