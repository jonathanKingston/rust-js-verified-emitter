// The TodoMVC snapshot JSON with the model it serialises, extracted on its own
// so tools/todo_json.mjs can check the emitted encode/decode in every output
// profile.
#[allow(dead_code)]
#[path = "../src/todo.rs"]
pub mod todo;
#[path = "../browser-rust/todomvc/src/json.rs"]
mod json;

pub use json::{decode, encode};
