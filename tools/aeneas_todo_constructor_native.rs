//! Test-only observation adapter calling unchanged production TodoMVC core.
#[allow(dead_code)]
#[path = "../src/todo.rs"]
mod todo;
fn main() {
    let model = todo::new_model();
    assert!(model.tasks.is_empty());
    println!(
        "{{\"tasks\":[],\"next_id\":{},\"filter\":{}}}",
        model.next_id, model.filter as u32
    );
}
