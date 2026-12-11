pub struct Count {
    pub stored: u32,
}
fn load(present: bool, value: u32) -> Option<Count> {
    if present {
        Some(Count { stored: value })
    } else {
        None
    }
}
pub fn read(present: bool, value: u32) -> u32 {
    let saved = load(present, value);
    match saved {
        Some(record) => record.stored,
        None => 23,
    }
}
