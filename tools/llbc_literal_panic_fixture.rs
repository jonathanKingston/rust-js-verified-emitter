pub fn check(allowed: bool, value: u32) -> u32 {
    if !allowed {
        panic!("literal fixture π");
    }
    value
}

pub fn ordered(allowed: bool, value: u32) -> u32 {
    let next = value + 1;
    if !allowed {
        panic!("check after addition");
    }
    next
}

pub fn delayed(allowed: bool, mut value: u32) -> u32 {
    let mut remaining = 3u32;
    while remaining > 0 {
        value += 1;
        if remaining == 2 && !allowed {
            panic!("second trip");
        }
        remaining -= 1;
    }
    value
}

pub fn dyn_format(value: u32) -> u32 {
    if value == 0 {
        panic!("dynamic value {value}");
    }
    value
}
