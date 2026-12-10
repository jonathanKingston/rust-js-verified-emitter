pub fn boundary(value: u8) -> u8 {
    match value {
        0 => 255,
        255 => 0,
        _ => value,
    }
}
pub fn grouped(value: u8) -> u32 {
    match value {
        0 | 1 | 255 => 10,
        _ => 20,
    }
}
pub fn local(value: u8) -> u32 {
    let mut result = match value {
        0 => 10,
        255 => 20,
        _ => 30,
    };
    if value == 3 {
        result += 1;
    }
    result
}
pub fn returning(value: u8) -> u8 {
    match value {
        0 => return 255,
        255 => return 0,
        _ => {}
    }
    value
}
pub fn looping(value: u8, mut steps: u32) -> u32 {
    let mut count = 0;
    while steps > 0 {
        count += match value {
            0 => 1,
            255 => 2,
            _ => 3,
        };
        steps -= 1;
    }
    count
}
pub fn byte_state(mut value: u8, mut steps: u32) -> u8 {
    while steps > 0 {
        value = match value {
            0 | 255 => 1,
            _ => 0,
        };
        steps -= 1;
    }
    value
}
