// Iterating in insertion order would violate BTreeMap ordering.
pub fn first() -> bool {
    let mut table = std::collections::BTreeMap::new();
    table.insert(String::new(), 1u32);
    table.first_key_value().is_some()
}
