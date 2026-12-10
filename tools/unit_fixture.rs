pub fn choose(grow: bool, x: u32, y: u32) -> u32 {
    if grow { x + y } else if x > y { x - y } else { y - x }
}
pub fn flag(n: u32, b: bool) -> bool { if n > 2 { b } else { false } }
pub fn answer() -> u32 { 42 }
