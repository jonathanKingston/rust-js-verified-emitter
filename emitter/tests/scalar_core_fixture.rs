pub fn adjust(value: u32, grow: bool) -> u32 {
    let mut next = value;
    if grow {
        if next < 7 {
            next += 2;
        }
    } else if next > 2 {
        next -= 2;
    }
    next
}
