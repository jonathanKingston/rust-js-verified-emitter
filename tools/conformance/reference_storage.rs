// Bounded legacy/native results and exact extracted inputs: see RESULTS.md.
pub struct Pair {
    pub left: u32,
    pub right: u32,
}

pub struct Outer {
    pub pair: Pair,
    pub saved: u32,
}

fn increment(pair: &mut Pair) {
    pair.left += 1;
}

fn observe(pair: &Pair) -> u32 {
    pair.left
}

// Small local-record baseline corresponding to src/update.rs.
pub fn local_call(left: u32) -> u32 {
    let mut pair = Pair { left, right: 0 };
    increment(&mut pair);
    pair.left
}

// Earlier write remains visible if the later increment panics.
pub fn write_then_check(pair: &mut Pair) {
    pair.right = 7;
    increment(pair);
}

// The shared observation ends before the later mutable borrow.
pub fn observe_then_write(pair: &mut Pair) -> u32 {
    let before = observe(pair);
    increment(pair);
    before
}

// Projected record storage and caller visibility across a private call.
pub fn nested_call(outer: &mut Outer) -> u32 {
    let before = outer.pair.left;
    increment(&mut outer.pair);
    outer.saved = before;
    outer.pair.left
}

// Native callers must supply distinct mutable borrows. JS same-object input
// is a boundary-policy probe, not a valid-Rust parity case.
pub fn distinct_arguments(first: &mut Pair, second: &mut Pair) -> u32 {
    first.left = 7;
    second.left += 1;
    first.left
}
