pub fn pair(x: u32, y: u32, i: u32) -> u32 {
    [x, y][i as usize]
}

pub fn repeat(i: u32, x: u32) -> u32 {
    [x, 0, x, 4294967295][i as usize]
}

pub fn arithmetic(i: u32, a: u32, b: u32) -> u32 {
    [a + 1, b - 1, 7][(i + 1) as usize]
}

pub fn offset(x: u32, i: u32) -> u32 {
    [x][(i - 1) as usize]
}

pub fn sum(i: u32, j: u32) -> u32 {
    [i, j][i as usize] + [j, 3][j as usize]
}
