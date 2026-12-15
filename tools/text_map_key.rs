pub fn unsupported() -> bool {
    let table = std::collections::BTreeMap::<u32, String>::new();
    table.is_empty()
}
