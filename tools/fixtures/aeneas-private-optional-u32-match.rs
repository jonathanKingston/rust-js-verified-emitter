#[inline(never)]
pub fn choose(present: bool, value: u32) -> Option<u32> {
    if present { Some(value) } else { None }
}

#[inline(never)]
pub fn checked_choice(present: bool, value: u32) -> Option<u32> {
    if present { Some(value + 1) } else { None }
}

pub fn select(present: bool, value: u32, fallback: u32) -> u32 {
    match choose(present, value) {
        Some(payload) => payload,
        None => fallback,
    }
}

pub fn checked_select(present: bool, value: u32, subtract: u32, fallback: u32) -> u32 {
    match checked_choice(present, value) {
        Some(payload) => payload - subtract,
        None => fallback,
    }
}

pub fn direct(value: Option<u32>, fallback: u32) -> u32 {
    match value {
        None => fallback,
        Some(payload) => payload,
    }
}

pub fn other(value: Option<u8>) -> u8 {
    match value {
        Some(payload) => payload,
        None => 7,
    }
}
