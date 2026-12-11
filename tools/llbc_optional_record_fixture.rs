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

struct OtherCount {
    stored: u32,
}

pub fn loop_read(present: bool, value: u32, mut remaining: u32) -> u32 {
    let initial = OtherCount { stored: 9 };
    let mut result = initial.stored;
    while remaining != 0 {
        remaining -= 1;
        let saved = load(present, value);
        match saved {
            Some(record) => result = record.stored,
            None => result = 23,
        }
    }
    result
}

pub fn loop_none_revisits(present: bool, value: u32, mut remaining: u32) -> u32 {
    let saved = load(present, value);
    let mut result = 9;
    while remaining != 0 {
        remaining -= 1;
        match saved {
            Some(record) => return record.stored,
            None => result = 23,
        }
    }
    result
}
