//! Isolated generic admission controls, not a replacement TodoMVC source.
pub struct Task {
    pub id: u32,
    pub title: String,
    pub completed: bool,
}

pub struct Container {
    pub tasks: Vec<Task>,
    pub next_id: u32,
}

pub fn empty_tasks() -> Vec<Task> {
    Vec::new()
}
pub fn empty_bytes() -> Vec<u8> {
    Vec::new()
}
pub fn empty_numbers() -> Vec<u32> {
    Vec::new()
}
pub fn empty_flags() -> Vec<bool> {
    Vec::new()
}
pub fn empty_text() -> Vec<String> {
    Vec::new()
}
pub fn container() -> Container {
    let tasks = empty_tasks();
    Container { tasks, next_id: 1 }
}

pub fn vector_parameter(value: Vec<u8>) -> Vec<u8> {
    value
}
pub fn nested_vector() -> Vec<Vec<u8>> {
    Vec::new()
}
pub fn unit_vector() -> Vec<()> {
    Vec::new()
}
pub fn pointer_vector() -> Vec<usize> {
    Vec::new()
}
pub fn product_vector() -> Vec<(u32, bool)> {
    Vec::new()
}
pub fn text_comparison(left: String, right: String) -> bool {
    left == right
}
