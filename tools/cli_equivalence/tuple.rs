pub fn tuple(x: u32, b: bool) -> u32 {
    let t = (x, b);
    if t.1 { t.0 } else { 0 }
}
