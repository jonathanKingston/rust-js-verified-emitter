#[path="llbc_vector_length_fixture.rs"]
mod fixture;
fn main() {
    let scalar=fixture::local_length();
    let records=fixture::record_length();
    assert!(scalar.values.is_empty()); assert!(records.tasks.is_empty());
    println!("{{\"length\":{},\"values\":[]}}",scalar.length);
    println!("{{\"length\":{},\"tasks\":[]}}",records.length);
}
