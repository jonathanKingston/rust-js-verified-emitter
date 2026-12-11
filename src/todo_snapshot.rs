// Generated from schemas/todo_snapshot.json by tools/gen_todo_snapshot.py.

pub struct SavedTask {
    pub id: u32,
    pub completed: bool,
    pub title: String,
}

pub struct Snapshot {
    pub version: u32,
    pub next_id: u32,
    pub tasks: Vec<SavedTask>,
}
