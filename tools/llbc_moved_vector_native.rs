#[path = "llbc_moved_vector_fixture.rs"]
#[allow(dead_code)]
mod fixture;
#[path = "../src/todo.rs"]
#[allow(dead_code)]
mod todo;

fn main() {
    let model = fixture::new_model();
    assert!(model.tasks.is_empty());
    println!(r#"{{"tasks":[]}}"#);
    let model = todo::new_model();
    assert!(model.tasks.is_empty());
    println!(
        r#"{{"tasks":[],"next_id":{},"filter":{}}}"#,
        model.next_id,
        model.filter as u32
    );
}
