unsafe extern "Rust" {
    safe fn format_count(count: u32) -> &'static str;
    safe fn set_element_text(id: &str, text: &str);
}

pub fn render(count: u32) {
    set_element_text("count", format_count(count));
}

pub fn panic_if_requested(requested: bool) -> u32 {
    if requested {
        panic!("intentional panic fixture");
    }
    7
}

pub fn indexed_value(index: u32) -> u32 {
    [7, 11][index as usize]
}
