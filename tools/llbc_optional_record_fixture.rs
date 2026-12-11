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

pub fn relay_read(present: bool, value: u32) -> u32 {
    let original = load(present, value);
    let moved = original;
    match moved {
        Some(record) => record.stored,
        None => 23,
    }
}

pub fn loop_reassign(present: bool, value: u32, mut remaining: u32) -> u32 {
    let mut candidate = load(present, value);
    let mut result = if present { 23 } else { 19 };
    loop {
        match candidate {
            Some(record) => {
                result = record.stored;
                let next = load(remaining != 0, remaining);
                candidate = next;
                if remaining != 0 {
                    remaining -= 1;
                }
            }
            None => break,
        }
    }
    result
}

fn consume(primary: Option<Count>, spare: Option<Count>) -> u32 {
    let fallback = match spare {
        Some(record) => record.stored,
        None => 23,
    };
    match primary {
        Some(record) => record.stored,
        None => fallback,
    }
}

fn advance(candidate: Option<Count>, remaining: u32) -> Option<Count> {
    let count = match candidate {
        Some(record) => record.stored,
        None => remaining,
    };
    load(count != 0, count)
}

pub fn call_consume(present: bool, value: u32) -> u32 {
    let candidate = load(present, value);
    let spare = load(!present, 17);
    consume(candidate, spare)
}

pub fn loop_call_consume(present: bool, value: u32, mut remaining: u32) -> u32 {
    let spare = load(false, 0);
    let mut candidate = load(present, value);
    while remaining != 0 {
        remaining -= 1;
        candidate = advance(candidate, remaining);
    }
    consume(candidate, spare)
}

struct ObservedDrop {
    stored: u32,
}

impl Drop for ObservedDrop {
    fn drop(&mut self) {
        assert!(self.stored != 0, "fixture destructor reached");
    }
}

fn consume_with_drop(candidate: Option<ObservedDrop>) -> u32 {
    match candidate {
        Some(record) => record.stored,
        None => 23,
    }
}

pub fn consume_drop(stored: u32) -> u32 {
    let candidate = Some(ObservedDrop { stored });
    consume_with_drop(candidate)
}
