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
pub fn flip(mut n: u32, mut flag: bool) -> bool {
    while n > 0 {
        flag = !flag;
        n -= 1;
    }
    flag
}
pub fn classify(mut n: u32, mut value: u32) -> u32 {
    while n > 0 {
        value = match value {
            0 => 1,
            1 => 2,
            _ => 0,
        };
        n -= 1;
    }
    value
}
fn bump(value: u32) -> u32 {
    value + 1
}
pub fn calls(mut n: u32, mut value: u32) -> u32 {
    while n > 0 {
        value = bump(value);
        n -= 1;
    }
    value
}
pub fn guarded(mut n: u32, value: u32) {
    while n > 0 {
        if value == 0 || value == 1 {
            panic!("loop guard");
        }
        if value == 7 {
            panic!("loop guard");
        }
        n -= 1;
    }
}
pub fn nested(mut n: u32, repeats: u32, value: u32) {
    while n > 0 {
        let mut inner = repeats;
        while inner > 0 {
            let _unused = value + 1;
            inner -= 1;
        }
        n -= 1;
    }
}
