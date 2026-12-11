pub struct Point {
    pub x: f64,
    pub y: f64,
    pub row: i32,
}

pub fn add_i32(left: i32, right: i32) -> i32 {
    left + right
}

pub fn sub_i32(left: i32, right: i32) -> i32 {
    left - right
}

pub fn mul_i32(left: i32, right: i32) -> i32 {
    left * right
}

pub fn div_i32(left: i32, right: i32) -> i32 {
    left / right
}

pub fn rem_i32(left: i32, right: i32) -> i32 {
    left % right
}

pub fn neg_i32(value: i32) -> i32 {
    -value
}

pub fn less_i32(left: i32, right: i32) -> bool {
    left < right
}

pub fn at_most_i32(left: i32, right: i32) -> bool {
    left <= right
}

pub fn equal_i32(left: i32, right: i32) -> bool {
    left == right
}

pub fn offset(value: i32) -> i32 {
    value - 3 + -7
}

pub fn sign(value: i32) -> u32 {
    match value {
        -1 => 1,
        0 => 2,
        1 => 3,
        _ => 0,
    }
}

pub fn add_f64(left: f64, right: f64) -> f64 {
    left + right
}

pub fn sub_f64(left: f64, right: f64) -> f64 {
    left - right
}

pub fn mul_f64(left: f64, right: f64) -> f64 {
    left * right
}

pub fn div_f64(left: f64, right: f64) -> f64 {
    left / right
}

pub fn rem_f64(left: f64, right: f64) -> f64 {
    left % right
}

pub fn neg_f64(value: f64) -> f64 {
    -value
}

pub fn less_f64(left: f64, right: f64) -> bool {
    left < right
}

pub fn at_least_f64(left: f64, right: f64) -> bool {
    left >= right
}

pub fn equal_f64(left: f64, right: f64) -> bool {
    left == right
}

pub fn different_f64(left: f64, right: f64) -> bool {
    left != right
}

pub fn scale(value: f64) -> f64 {
    value * 2.5 - 0.1 + -0.0
}

pub fn i32_to_f64(value: i32) -> f64 {
    value as f64
}

pub fn u32_to_f64(value: u32) -> f64 {
    value as f64
}

pub fn f64_to_i32(value: f64) -> i32 {
    value as i32
}

pub fn f64_to_u32(value: f64) -> u32 {
    value as u32
}

pub fn i32_to_u32(value: i32) -> u32 {
    value as u32
}

pub fn u32_to_i32(value: u32) -> i32 {
    value as i32
}

fn centre(point: Point) -> f64 {
    (point.x + point.y) / 2.0 + point.row as f64
}

pub fn midpoint(x: f64, y: f64, row: i32) -> f64 {
    centre(Point { x, y, row })
}

pub fn make_point(x: f64, row: i32) -> Point {
    Point {
        x,
        y: -x,
        row: row * 2,
    }
}
