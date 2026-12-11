//! Pure and private functional inputs lowered from actual Rust.
pub struct Item {
    pub id: u32,
    pub active: bool,
    pub title: String,
}

pub struct Collection {
    pub items: Vec<Item>,
    pub ready: bool,
}

pub fn preserve(values: Vec<u32>) -> Vec<u32> {
    values
}

pub fn set_ready(collection: &mut Collection, ready: bool) -> bool {
    let prior = collection.ready;
    collection.ready = ready;
    prior
}
