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

#[cfg(save_arm_fixture)]
mod branch {
    use super::{Snapshot, persist};

    pub struct SavedCount {
        pub value: u32,
    }
    unsafe extern "Rust" {
        safe fn open_saved(key: &str) -> Option<SavedCount>;
    }
    struct Model {
        count: u32,
    }
    struct State {
        model: Model,
    }

    fn build_snapshot(model: &Model) -> Snapshot {
        Snapshot {
            version: 1,
            next_id: model.count,
            tasks: Vec::new(),
        }
    }

    fn save_or_observe(state: &State, save: bool) -> u32 {
        if save {
            persist("fixture", &build_snapshot(&state.model));
        }
        state.model.count
    }

    pub fn save_readonly_if(mode: u32) -> u32 {
        let count = match open_saved("read-count") {
            Some(saved) => saved.value,
            None => 92,
        };
        let state = State {
            model: Model { count },
        };
        let save = mode == 1;
        save_or_observe(&state, save)
    }
}

#[cfg(save_arm_fixture)]
pub use branch::{SavedCount, save_readonly_if};
