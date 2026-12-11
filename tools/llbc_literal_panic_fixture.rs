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

pub fn dyn_format(value: u32) -> u32 {
    if value == 0 {
        panic!("dynamic value {value}");
    }
    value
}
