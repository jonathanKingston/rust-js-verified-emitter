pub fn chain(a: u32, b: u32) -> u32 {
    let x = a + 1;
    let y = b - 1;
    x + y
}
pub fn shared_join(a: u32, b: u32, flag: bool) -> u32 {
    let selected = if flag { a + b } else { a - b };
    let adjusted = selected + 2;
    adjusted - b
}
pub fn unused_check(a: u32) -> u32 {
    let _unused = a + 1;
    42
}
pub fn lazy_and(left: bool, value: u32) -> bool {
    left && value + 1 > 0
}
pub fn lazy_or(left: bool, value: u32) -> bool {
    left || value + 1 > 0
}
pub fn equal_u32(a: u32, b: u32) -> bool {
    a == b
}
pub fn different_u32(a: u32, b: u32) -> bool {
    a != b
}
pub fn equal_bool(a: bool, b: bool) -> bool {
    a == b
}
pub fn different_bool(a: bool, b: bool) -> bool {
    a != b
}
pub fn negate(value: bool) -> bool {
    !value
}
pub fn copied(a: u32, flag: bool) -> bool {
    let first = a == 7;
    let second = !flag;
    first == second
}
pub fn explicit_trap(value: u32, trap: bool) -> u32 {
    if trap {
        panic!("scalar trap");
    }
    value
}

pub fn classify(value: u32) -> u32 {
    match value {
        0 | 7 => 10,
        1 => 20,
        u32::MAX => 30,
        _ => 40,
    }
}
pub fn checked_subject(value: u32) -> u32 {
    match value + 1 {
        0 | 7 => 10,
        1 => 20,
        u32::MAX => 30,
        _ => 40,
    }
}
pub fn match_result(value: u32, other: u32) -> u32 {
    let selected = match value {
        0 | 7 => other + 1,
        1 => other - 1,
        _ => other,
    };
    selected + value
}
pub fn match_bool(value: u32) -> bool {
    match value {
        0 | 7 => true,
        u32::MAX => false,
        _ => value > 1,
    }
}
pub fn nested_matches(value: u32, other: u32) -> u32 {
    match value {
        0 => match other {
            1 | 9 => 7,
            _ => 3,
        },
        1 | 7 => value + other,
        _ => other - 1,
    }
}
pub fn fallback_binding(value: u32) -> u32 {
    match value {
        0 => 10,
        other => other + 1,
    }
}

pub fn selected_subject(value: u32, other: u32, grow: bool) -> u32 {
    let selected = if grow { value + 1 } else { other - 1 };
    match selected {
        0 | 7 => other,
        u32::MAX => value,
        fallback => fallback,
    }
}

pub fn noop() {}
pub fn checked_discard(value: u32) {
    let _checked = value + 1;
}
pub fn branch_unit(a: u32, b: u32, grow: bool) {
    if grow {
        let _checked = a + b;
    } else {
        let _checked = a - b;
    }
}
pub fn unit_match(value: u32) {
    match value {
        0 | 7 => (),
        1 => {
            let _checked = value - 2;
        }
        _ => {
            let _checked = value + 1;
        }
    }
}
pub fn unit_copy() {
    let x = ();
    let y = x;
    y
}
pub fn assert_unit(value: u32, trap: bool) {
    if trap {
        panic!("unit trap");
    }
    let _checked = value + 1;
}
pub fn unit_argument(_value: ()) -> u32 {
    42
}

pub fn unit_ignore(value: u32) {
    let _ = value;
}
