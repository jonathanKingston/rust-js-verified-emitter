pub fn read(x: Option<u32>) -> u32 {
    match x {
        Some(v) => v,
        None => 7,
    }
}
pub fn read_i(x: Option<i32>) -> i32 {
    match x {
        Some(v) => v,
        None => -7,
    }
}
pub fn read_b(x: Option<bool>) -> bool {
    match x {
        Some(v) => v,
        None => true,
    }
}
pub fn add(x: Option<u32>, y: u32) -> u32 {
    match x {
        Some(v) => v + y,
        None => y,
    }
}
pub fn has(x: Option<u32>) -> bool {
    match x {
        Some(_) => true,
        None => false,
    }
}
pub fn unused(_x: Option<u32>) -> u32 {
    7
}
pub fn twice(x: Option<u32>) -> u32 {
    let a = match x {
        Some(n) => n,
        None => 0,
    };
    match x {
        Some(k) => k + a,
        None => 0,
    }
}
pub fn late(x: Option<u32>, y: u32) -> u32 {
    let b = y + 1;
    match x {
        Some(k) => k + b,
        None => 7,
    }
}
pub fn some(x: i32) -> Option<i32> {
    Some(x)
}
pub fn some_b(x: bool) -> Option<bool> {
    Some(!x)
}
pub fn some_u(x: u32, flag: bool) -> Option<u32> {
    if flag { Some(x) } else { None }
}
pub fn cross(a: Option<u32>, b: Option<u32>) -> u32 {
    let left = match a {
        Some(n) => n,
        None => 0,
    };
    match b {
        Some(n) => n + left,
        None => left,
    }
}
pub fn is_present(x: Option<bool>) -> bool {
    match x {
        None => false,
        Some(_) => true,
    }
}
pub fn is_present_i(x: Option<i32>) -> bool {
    match x {
        None => false,
        Some(_) => true,
    }
}

pub fn double(input: Option<u32>) -> Option<u32> {
    match input {
        Some(x) => Some(x + x),
        None => None,
    }
}
pub fn invert(input: Option<bool>) -> Option<bool> {
    match input {
        Some(x) => Some(!x),
        None => None,
    }
}
pub fn rebox(input: Option<i32>) -> Option<i32> {
    match input {
        Some(x) => Some(x),
        None => None,
    }
}
