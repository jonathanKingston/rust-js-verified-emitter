pub struct Entry {
    pub id: u32,
    pub title: String,
}

pub struct Snapshot {
    pub items: Vec<Entry>,
}

unsafe extern "Rust" {
    safe fn open_snapshot(key: &str) -> Option<Snapshot>;
}

fn read_element(snapshot: &Snapshot, index: u32) -> u32 {
    let entry = &snapshot.items[index as usize];
    entry.id
}

pub fn read_index(index: u32) -> u32 {
    match open_snapshot("fixture-index") {
        Some(snapshot) => read_element(&snapshot, index),
        None => 0,
    }
}

pub fn preserve_element_drop(_entry: Entry) {}

#[cfg(native_oracle)]
static LENGTH: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(0);

#[cfg(native_oracle)]
#[unsafe(export_name = "open_snapshot")]
pub fn oracle_open(key: &str) -> Option<Snapshot> {
    assert_eq!(key, "fixture-index");
    let length = LENGTH.load(std::sync::atomic::Ordering::Relaxed);
    (length >= 0).then(|| Snapshot {
        items: (0..length as u32)
            .map(|id| Entry {
                id: id + 17,
                title: id.to_string(),
            })
            .collect(),
    })
}

#[cfg(native_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for (length, index) in [
        (-1, u32::MAX),
        (0, 0),
        (3, 0),
        (3, 2),
        (3, 3),
        (3, u32::MAX),
        (128, 127),
    ] {
        LENGTH.store(length, std::sync::atomic::Ordering::Relaxed);
        match std::panic::catch_unwind(|| read_index(index)) {
            Ok(value) => println!("{value}"),
            Err(_) => println!("bounds"),
        }
    }
}
