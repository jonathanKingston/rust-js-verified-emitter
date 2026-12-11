//! Actual Rust vector lengths in scalar and nominal-record contexts.
pub struct Item {
    pub id: u32,
}

pub struct Inventory {
    pub items: Vec<Item>,
}

pub fn below(values: &Vec<u32>, limit: u32) -> bool {
    values.len() < limit as usize
}

pub fn above(inventory: &Inventory, limit: u32) -> bool {
    let length = inventory.items.len();
    length > limit as usize
}

#[inline(never)]
pub fn len_words(values: &Vec<u32>) -> usize {
    values.len()
}

pub fn below_via_call(values: &Vec<u32>, limit: u32) -> bool {
    len_words(values) < limit as usize
}

pub fn unsupported_element(values: &Vec<Vec<u32>>, limit: u32) -> bool {
    values.len() < limit as usize
}
