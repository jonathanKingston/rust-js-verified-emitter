// An opaque host token cannot be consumed with Rust move semantics.
pub fn consume(table: std::collections::BTreeMap<String, u32>) -> bool {
    table.is_empty()
}
