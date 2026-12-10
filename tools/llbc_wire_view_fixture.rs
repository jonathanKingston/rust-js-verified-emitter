pub struct Saved {
    pub version: u32,
    pub enabled: bool,
}

unsafe extern "Rust" {
    safe fn open_saved(key: &str) -> Option<Saved>;
}

pub fn read_version() -> u32 {
    match open_saved("wire-demo") {
        Some(saved) => {
            let first = &saved;
            let second = &*first;
            if second.enabled { first.version } else { 0 }
        }
        None => 23,
    }
}
