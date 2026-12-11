//! Rust source controls for an owned, functional vector append.
pub struct Item {
    pub id: u32,
    pub active: bool,
}

pub fn append_two(first: u32, second: u32) -> Vec<u32> {
    let mut items = Vec::new();
    items.push(first);
    items.push(second);
    items
}

pub fn append_flag(flag: bool) -> Vec<bool> {
    let mut items = Vec::new();
    items.push(flag);
    items
}

pub fn append_record(id: u32, active: bool) -> Vec<Item> {
    let mut items = Vec::new();
    items.push(Item { id, active });
    items
}

pub fn append_external(mut input: Vec<u32>, value: u32) -> Vec<u32> {
    input.push(value);
    input
}
