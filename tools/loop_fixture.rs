#![allow(dead_code)]
// Scalar loops deliberately avoid widths/operations outside current admission.
pub fn rotate(mut n: u32, mut a: u32, mut b: u32) -> u32 {
    while n > 0 {
        let saved = a;
        a = b;
        b = saved;
        n -= 1;
    }
    a
}
fn advance(value: u32) -> u32 {
    value + 1
}
pub fn calls(mut n: u32, mut value: u32) -> u32 {
    while n > 0 {
        value = advance(value);
        n -= 1;
    }
    value
}
pub fn initialized(mut n: u32) -> u32 {
    let result;
    loop {
        if n == 0 {
            result = 7;
            break;
        }
        if n == 1 {
            result = 8;
            break;
        }
        n -= 1;
    }
    result
}
pub fn nested(mut outer: u32, mut inner: u32) -> u32 {
    let mut total = 0;
    'outer: loop {
        if outer == 0 {
            break;
        }
        outer -= 1;
        loop {
            if inner == 0 {
                continue 'outer;
            }
            inner -= 1;
            total += 1;
            if total == 7 {
                break 'outer;
            }
            if total == 3 {
                break;
            }
        }
    }
    total
}
pub fn classify(mut n: u32, mut value: u32) -> u32 {
    while n > 0 {
        n -= 1;
        match value {
            0 | 7 => value += 1,
            4294967295 => break,
            _ => value -= 1,
        }
        if value == 6 {
            continue;
        }
        value += 1;
    }
    value
}
pub fn ignored(mut n: u32, value: u32) {
    while n > 0 {
        let _unused = value + 1;
        n -= 1;
    }
}
pub struct State {
    pub value: u32,
    pub enabled: bool,
}
pub fn record(mut n: u32, value: u32) -> State {
    let mut state = State {
        value,
        enabled: false,
    };
    while n > 0 {
        state.value += 1;
        if state.enabled {
            state.enabled = false;
        } else {
            state.enabled = true;
        }
        n -= 1;
    }
    state
}

pub fn endless() -> u32 {
    loop {}
}
