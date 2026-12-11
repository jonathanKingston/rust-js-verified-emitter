pub fn mul_u32(left: u32, right: u32) -> u32 {
    left * right
}

pub fn div_u32(left: u32, right: u32) -> u32 {
    left / right
}

pub fn rem_u32(left: u32, right: u32) -> u32 {
    left % right
}

pub fn and_u32(left: u32, right: u32) -> u32 {
    left & right
}

pub fn or_u32(left: u32, right: u32) -> u32 {
    left | right
}

pub fn xor_u32(left: u32, right: u32) -> u32 {
    left ^ right
}

pub fn not_u32(value: u32) -> u32 {
    !value
}

pub fn shl_u32(value: u32, amount: u32) -> u32 {
    value << amount
}

pub fn shr_u32(value: u32, amount: u32) -> u32 {
    value >> amount
}

pub fn and_i32(left: i32, right: i32) -> i32 {
    left & right
}

pub fn or_i32(left: i32, right: i32) -> i32 {
    left | right
}

pub fn xor_i32(left: i32, right: i32) -> i32 {
    left ^ right
}

pub fn not_i32(value: i32) -> i32 {
    !value
}

pub fn shl_i32(value: i32, amount: u32) -> i32 {
    value << amount
}

pub fn shr_i32(value: i32, amount: u32) -> i32 {
    value >> amount
}

pub fn shr_by_i32(value: u32, amount: i32) -> u32 {
    value >> amount
}

pub fn low_byte(value: u32) -> u32 {
    value & 0xff
}

pub fn pack(high: u32, low: u32) -> u32 {
    (high << 16) | (low & 0xffff)
}

pub fn even(value: u32) -> bool {
    value % 2 == 0
}
