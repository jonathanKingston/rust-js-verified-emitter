pub struct Task {
    pub id: u32,
    pub done: bool,
    pub title: String,
}

#[derive(Clone, Copy)]
#[repr(u32)]
pub enum Filter {
    All = 0,
    Active = 1,
}

pub struct Model {
    pub tasks: Vec<Task>,
    pub next_id: u32,
    pub filter: Filter,
}

pub struct Snapshot {
    pub items: Vec<Task>,
}

unsafe extern "Rust" {
    safe fn open_snapshot(key: &str) -> Option<Snapshot>;
}

fn new_model() -> Model {
    let tasks = Vec::new();
    Model {
        tasks,
        next_id: 7,
        filter: Filter::Active,
    }
}

fn occupied_length(snapshot: &Snapshot) -> Model {
    let mut model = new_model();
    #[cfg(alias_owner)]
    let _shared = &model;
    model.next_id = snapshot.items.len() as u32;
    model
}

fn occupied_index(snapshot: &Snapshot, index: u32) -> Model {
    let mut model = new_model();
    model.next_id = {
        let selected = &snapshot.items[index as usize];
        selected.id
    };
    model
}

pub fn read_length() -> Model {
    match open_snapshot("model-cleanup") {
        Some(snapshot) => occupied_length(&snapshot),
        None => new_model(),
    }
}

pub fn read_index(index: u32) -> Model {
    match open_snapshot("model-cleanup") {
        Some(snapshot) => occupied_index(&snapshot, index),
        None => new_model(),
    }
}

// Retain the exact generated element destructor in Charon's source inventory.
pub fn preserve_element_drop(_task: Task) {}

#[cfg(user_drop)]
impl Drop for Model {
    fn drop(&mut self) {
        self.next_id = 99;
    }
}

#[cfg(native_oracle)]
static LENGTH: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(0);

#[cfg(native_oracle)]
#[unsafe(export_name = "open_snapshot")]
pub fn native_open(key: &str) -> Option<Snapshot> {
    assert_eq!(key, "model-cleanup");
    let len = LENGTH.load(std::sync::atomic::Ordering::Relaxed);
    (len >= 0).then(|| Snapshot {
        items: (0..len as u32)
            .map(|id| Task {
                id: id + 23,
                done: false,
                title: id.to_string(),
            })
            .collect(),
    })
}

#[cfg(native_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for (index_mode, len, index) in [
        (false, -1, 0),
        (false, 0, 0),
        (false, 3, 0),
        (false, 128, 0),
        (true, -1, u32::MAX),
        (true, 0, 0),
        (true, 3, 2),
        (true, 3, 3),
        (true, 3, u32::MAX),
    ] {
        LENGTH.store(len, std::sync::atomic::Ordering::Relaxed);
        let model = std::panic::catch_unwind(|| {
            if index_mode {
                read_index(index)
            } else {
                read_length()
            }
        });
        match model {
            Ok(Model {
                tasks,
                next_id,
                filter,
            }) => {
                assert!(tasks.is_empty());
                assert!(matches!(filter, Filter::Active));
                println!("{next_id}");
            }
            Err(_) => println!("bounds"),
        }
    }
}
