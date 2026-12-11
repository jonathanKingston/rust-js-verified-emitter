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

unsafe extern "Rust" {
    safe fn persist(key: &str, value: &Snapshot);
}

fn make_snapshot(next_id: u32) -> Snapshot {
    Snapshot {
        version: 1,
        next_id,
        tasks: Vec::new(),
    }
}

pub fn save_fresh(next_id: u32) {
    persist("fixture", &make_snapshot(next_id));
}

// Retain a genuine row destructor without baking a vector-size fact into
// the source witness. The save path still constructs the same empty record.
#[cfg(retain_saved_task_release)]
pub fn release_saved_task(_task: SavedTask) {}

#[cfg(custom_saved_task_drop)]
impl Drop for SavedTask {
    fn drop(&mut self) {
        self.completed = !self.completed;
    }
}
