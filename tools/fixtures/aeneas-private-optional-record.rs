pub struct Item {
    pub key: u32,
    pub active: bool,
}

pub struct Other {
    pub key: u32,
    pub active: bool,
}

#[inline(never)]
pub fn choose(present: bool, key: u32, active: bool) -> Option<Item> {
    if present {
        Some(Item { key, active })
    } else {
        None
    }
}

pub fn sentinel(raw: u32) -> Option<Item> {
    if raw == 0 {
        None
    } else {
        Some(Item { key: raw, active: true })
    }
}

pub fn selected(present: bool, key: u32, active: bool, fallback: u32) -> u32 {
    match choose(present, key, active) {
        Some(item) => item.key,
        None => fallback,
    }
}

pub fn other(item: Other) -> Option<Other> {
    Some(item)
}

pub fn optional_param(item: Option<Item>) -> Option<Item> {
    item
}

pub fn scalar() -> Option<u32> {
    Some(0)
}

pub fn nonnominal() -> Option<(u32, bool)> {
    Some((0, true))
}
