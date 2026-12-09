#![allow(dead_code)]
// Source fixtures for the loop-state encoding proof; not compiler adapters.
pub fn rotate(mut n: u32, mut a: u32, mut b: u32) -> u32 {
    while n > 0 {
        let saved = a;
        a = b;
        b = saved;
        n -= 1;
    }
    a
}
pub fn captured(mut n: u32, value: u32) {
    while n > 0 {
        let _unused = value + 1;
        n -= 1;
    }
}
