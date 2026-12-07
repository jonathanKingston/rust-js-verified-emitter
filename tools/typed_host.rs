unsafe extern "Rust" {
    safe fn query_value(index: u32) -> Option<String>;
}

pub fn find(index: u32) -> Option<Option<String>> {
    if index == 0 {
        None
    } else {
        Some(query_value(index))
    }
}

pub fn absent(value: Option<String>) -> bool {
    match value {
        None => true,
        Some(_) => false,
    }
}
