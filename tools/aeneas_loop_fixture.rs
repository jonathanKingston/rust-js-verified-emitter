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
pub struct LoopState {
    pub value: u32,
    pub enabled: bool,
}
pub fn record(mut n: u32, value: u32) -> LoopState {
    let mut state = LoopState {
        value,
        enabled: false,
    };
    while n > 0 {
        state.value += 1;
        state.enabled = !state.enabled;
        n -= 1;
    }
    state
}
pub struct LoopSnapshot {
    pub before: LoopState,
    pub after: LoopState,
}
pub fn snapshot(n: u32, value: u32) -> LoopSnapshot {
    LoopSnapshot {
        before: LoopState {
            value,
            enabled: false,
        },
        after: record(n, value),
    }
}
pub fn multi(mut n: u32, a: u32, b: u32) -> LoopSnapshot {
    let mut first = LoopState {
        value: a,
        enabled: false,
    };
    let mut second = LoopState {
        value: b,
        enabled: true,
    };
    while n > 0 {
        first.value += 1;
        first.enabled = !first.enabled;
        second.value += 2;
        second.enabled = !second.enabled;
        n -= 1;
    }
    LoopSnapshot {
        before: first,
        after: second,
    }
}
#[inline(never)]
fn build_state(value: u32, enabled: bool) -> LoopState {
    LoopState { value, enabled }
}
pub fn complex(mut n: u32, a: u32, b: u32) -> LoopSnapshot {
    let mut first = build_state(a, false);
    let mut second = build_state(b, true);
    while n > 0 {
        first = build_state(first.value + 1, !first.enabled);
        second = build_state(second.value + 2, !second.enabled);
        n -= 1;
    }
    LoopSnapshot {
        before: first,
        after: second,
    }
}
