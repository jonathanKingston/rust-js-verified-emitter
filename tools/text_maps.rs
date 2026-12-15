// Vetch's direct LLBC path, with both persistent and local maps.
use std::collections::BTreeMap;

pub fn definitions(key: &str, other: &str) -> bool {
    let mut table = BTreeMap::new();
    table.insert(key.to_owned(), other.to_owned());
    table.contains_key(other)
}

pub fn labels() -> BTreeMap<String, u32> {
    BTreeMap::new()
}

pub fn texts() -> BTreeMap<String, String> {
    BTreeMap::new()
}

pub fn put(table: &mut BTreeMap<String, u32>, key: &str, value: u32) -> Option<u32> {
    table.insert(key.to_owned(), value)
}

pub fn put_text(table: &mut BTreeMap<String, String>, key: &str, value: &str) -> Option<String> {
    table.insert(key.to_owned(), value.to_owned())
}

pub fn read(table: &BTreeMap<String, u32>, key: &str) -> Option<u32> {
    match table.get(key) {
        Some(value) => Some(*value),
        None => None,
    }
}

pub fn read_text(table: &BTreeMap<String, String>, key: &str) -> Option<String> {
    match table.get(key) {
        Some(value) => Some(value.clone()),
        None => None,
    }
}

pub fn erase(table: &mut BTreeMap<String, u32>, key: &str) -> Option<u32> {
    table.remove(key)
}

pub fn count(table: &BTreeMap<String, u32>) -> u32 {
    table.len() as u32
}

pub fn empty(table: &BTreeMap<String, u32>) -> bool {
    table.is_empty()
}
