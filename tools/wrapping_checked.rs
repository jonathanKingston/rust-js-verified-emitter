fn or_zero(value: Option<u32>) -> u32 {
    match value {
        Some(value) => value,
        None => 0,
    }
}

fn found(value: Option<i32>) -> bool {
    match value {
        Some(_) => true,
        None => false,
    }
}

pub fn wrapping_add_u32(left: u32, right: u32) -> u32 {
    left.wrapping_add(right)
}

pub fn wrapping_sub_u32(left: u32, right: u32) -> u32 {
    left.wrapping_sub(right)
}

pub fn wrapping_mul_u32(left: u32, right: u32) -> u32 {
    left.wrapping_mul(right)
}

pub fn wrapping_neg_u32(value: u32) -> u32 {
    value.wrapping_neg()
}

pub fn wrapping_shl_u32(value: u32, amount: u32) -> u32 {
    value.wrapping_shl(amount)
}

pub fn wrapping_shr_u32(value: u32, amount: u32) -> u32 {
    value.wrapping_shr(amount)
}

pub fn wrapping_add_i32(left: i32, right: i32) -> i32 {
    left.wrapping_add(right)
}

pub fn wrapping_sub_i32(left: i32, right: i32) -> i32 {
    left.wrapping_sub(right)
}

pub fn wrapping_mul_i32(left: i32, right: i32) -> i32 {
    left.wrapping_mul(right)
}

pub fn wrapping_neg_i32(value: i32) -> i32 {
    value.wrapping_neg()
}

pub fn wrapping_shl_i32(value: i32, amount: u32) -> i32 {
    value.wrapping_shl(amount)
}

pub fn wrapping_shr_i32(value: i32, amount: u32) -> i32 {
    value.wrapping_shr(amount)
}

pub fn checked_add_u32(left: u32, right: u32) -> u32 {
    or_zero(left.checked_add(right))
}

pub fn checked_sub_u32(left: u32, right: u32) -> u32 {
    or_zero(left.checked_sub(right))
}

pub fn checked_mul_u32(left: u32, right: u32) -> u32 {
    or_zero(left.checked_mul(right))
}

pub fn checked_div_u32(left: u32, right: u32) -> u32 {
    or_zero(left.checked_div(right))
}

pub fn checked_rem_u32(left: u32, right: u32) -> u32 {
    or_zero(left.checked_rem(right))
}

pub fn checked_add_i32(left: i32, right: i32) -> i32 {
    match left.checked_add(right) {
        Some(sum) => sum,
        None => -1,
    }
}

pub fn checked_sub_i32(left: i32, right: i32) -> bool {
    found(left.checked_sub(right))
}

pub fn checked_mul_i32(left: i32, right: i32) -> i32 {
    match left.checked_mul(right) {
        Some(product) => product,
        None => 7,
    }
}

pub fn checked_div_i32(left: i32, right: i32) -> i32 {
    match left.checked_div(right) {
        Some(quotient) => quotient,
        None => 7,
    }
}

pub fn checked_rem_i32(left: i32, right: i32) -> i32 {
    match left.checked_rem(right) {
        Some(remainder) => remainder,
        None => 7,
    }
}

pub fn checked_neg_i32(value: i32) -> bool {
    found(value.checked_neg())
}
