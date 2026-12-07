unsafe extern "Rust" {
    safe fn query_value(index: u32) -> Option<String>;
    safe fn mark(tag: u32) -> u32;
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

fn second_if_first(left: u32, right: u32) -> u32 {
    if left == 7 { right } else { 0 }
}

pub fn evaluation_order() -> Vec<u32> {
    let mut result = Vec::new();
    result.push(second_if_first(mark(7), mark(8)));
    result.push(mark(9));
    result
}
