// Additive paired probe; bounded results and exact tested inputs in RESULTS.md.
pub struct Pair {
    pub left: u32,
    pub right: u32,
}

pub fn write_before(first: &mut Pair, second: &mut Pair) -> u32 {
    first.left = 7;
    second.left += 1;
    first.left
}

pub fn write_after(first: &mut Pair, second: &mut Pair) -> u32 {
    second.left += 1;
    first.left = 7;
    first.left
}
