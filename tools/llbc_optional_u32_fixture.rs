pub struct Owned {
    pub editing: Option<u32>,
}

pub fn owned_editing() -> Owned {
    Owned { editing: None }
}

pub fn owned_zero() -> Owned {
    Owned { editing: Some(0) }
}

pub fn owned_max() -> Owned {
    Owned {
        editing: Some(4_294_967_295),
    }
}

pub fn owned_some(value: u32) -> Owned {
    Owned {
        editing: Some(value),
    }
}

pub struct Pair {
    pub first: Option<u32>,
    pub second: Option<u32>,
}

pub fn copied(value: u32) -> Pair {
    let selected = Some(value);
    Pair {
        first: selected,
        second: selected,
    }
}

pub fn bare_output() -> Option<u32> {
    None
}

pub fn bare_input(_value: Option<u32>) -> bool {
    true
}

pub fn bare_bool() -> Option<bool> {
    None
}

pub fn bare_usize() -> Option<usize> {
    None
}

pub fn unsupported_ref() -> Option<&'static u32> {
    None
}

fn load_editing(present: bool, value: u32) -> Option<u32> {
    if present { Some(value) } else { None }
}

pub fn read_editing(present: bool, value: u32) -> u32 {
    let saved = load_editing(present, value);
    match saved {
        Some(value) => value,
        None => 23,
    }
}

pub fn read_editing_twice(present: bool, value: u32) -> u32 {
    let saved = load_editing(present, value);
    let first = match saved {
        Some(value) => value,
        None => 23,
    };
    match saved {
        Some(value) => {
            if value == first {
                value
            } else {
                99
            }
        }
        None => first,
    }
}

pub fn loop_editing(mut present: bool, value: u32, mut remaining: u32) -> u32 {
    let mut last = 5;
    let mut next_value = value;
    while remaining != 0 {
        remaining -= 1;
        let saved = load_editing(present, next_value);
        match saved {
            Some(payload) => {
                last = payload;
                present = false;
                continue;
            }
            None => {
                if remaining == 0 {
                    break;
                }
                present = true;
                next_value = 17;
            }
        }
    }
    last
}

pub fn loop_nested(present: bool, value: u32, mut outer: u32) -> u32 {
    let saved = load_editing(present, value);
    let mut last = 5;
    while outer != 0 {
        outer -= 1;
        match saved {
            Some(payload) => {
                let mut inner = outer;
                let mut visited = 0u32;
                while inner != 0 {
                    visited += 1;
                    inner -= 1;
                    if inner == 1 {
                        break;
                    }
                }
                if visited == 7 {
                    return 9;
                }
                last = payload;
            }
            None => {
                if outer != 0 {
                    continue;
                }
                last = 23;
            }
        }
    }
    last
}
