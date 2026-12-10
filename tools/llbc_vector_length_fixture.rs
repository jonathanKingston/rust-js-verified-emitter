//! Real extraction fixture: one adjacent shared loan of a freshly owned vector.
//! This does not model public App references, listeners, mutation or escaped loans.
pub struct LengthReport { pub length: usize, pub values: Vec<u32> }
pub fn local_length() -> LengthReport {
    let values = Vec::new();
    LengthReport { length: values.len(), values }
}

pub struct Task { pub id: u32 }
pub struct TaskLengthReport { pub length: usize, pub tasks: Vec<Task> }
pub fn record_length() -> TaskLengthReport {
    let tasks = Vec::new();
    TaskLengthReport { length: tasks.len(), tasks }
}
