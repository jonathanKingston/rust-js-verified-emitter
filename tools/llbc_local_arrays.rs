// Same expression family with immutable bindings, immediate reads and
// ordinary scalar control. The host fixture retains the inline literal case.
pub fn lookup(i: u32) -> u32 {
    let table = [3, 8, 13];
    table[i as usize]
}

pub fn offset(i: u32) -> u32 {
    let table = [3, 8, 13];
    table[(i + 1) as usize]
}

pub fn reverse(i: u32) -> u32 {
    let table = [3, 8, 13];
    table[(2 - i) as usize]
}

pub fn constant() -> u32 {
    let table = [3, 8, 13];
    table[1]
}

pub fn from_argument(i: u32, a: u32) -> u32 {
    let table = [a, 8, 13];
    table[i as usize]
}

pub fn from_arguments(a: u32, b: u32, c: u32, i: u32) -> u32 {
    let table = [a, b, c, 7];
    table[i as usize]
}

pub fn choose(i: u32, enabled: bool) -> u32 {
    let table = [3, 8, 13];
    if enabled { table[i as usize] } else { 0 }
}

pub fn plus(i: u32, extra: u32) -> u32 {
    let table = [3, 8, 13];
    table[i as usize] + extra
}

pub fn sum(i: u32, j: u32) -> u32 {
    let table = [3, 8, 13];
    table[i as usize] + table[j as usize]
}

pub fn pair(i: u32) -> u32 {
    let xs = [3, 8, 13];
    let ys = [11, 23];
    xs[i as usize] + ys[i as usize]
}
