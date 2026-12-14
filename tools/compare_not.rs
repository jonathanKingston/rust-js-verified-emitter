// Unsigned ordering and boolean negation in the default emitter.

pub fn le_u32(left: u32, right: u32) -> bool {
    left <= right
}

pub fn ge_u32(left: u32, right: u32) -> bool {
    left >= right
}

pub fn le_u8(left: u32, right: u32) -> bool {
    (left as u8) <= (right as u8)
}

pub fn lt_u8(left: u32, right: u32) -> bool {
    (left as u8) < (right as u8)
}

pub fn ge_usize(left: u32, right: u32) -> bool {
    (left as usize) >= (right as usize)
}

pub fn gt_usize(left: u32, right: u32) -> bool {
    left as usize > right as usize
}

pub fn not(value: bool) -> bool {
    !value
}

pub fn outside(value: u32, low: u32, high: u32) -> bool {
    !(value >= low && value <= high)
}

pub fn clamp(value: u32, low: u32, high: u32) -> u32 {
    if value <= low {
        low
    } else if value >= high {
        high
    } else {
        value
    }
}
