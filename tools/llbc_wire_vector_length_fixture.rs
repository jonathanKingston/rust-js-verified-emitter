pub struct Entry {
    pub id: u32,
    pub title: String,
}

pub struct Snapshot {
    pub marker: u32,
    pub items: Vec<Entry>,
}

unsafe extern "Rust" {
    safe fn open_snapshot(key: &str) -> Option<Snapshot>;
}

fn count(snapshot: &Snapshot) -> usize {
    snapshot.items.len()
}

pub fn read_count() -> usize {
    match open_snapshot("fixture-count") {
        Some(snapshot) => count(&snapshot),
        None => 0,
    }
}

pub fn preserve_element_drop(_entry: Entry) {}


#[cfg(native_oracle)]
static LENGTH: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(0);

#[cfg(native_oracle)]
#[unsafe(export_name = "open_snapshot")]
pub fn native_snapshot(key: &str) -> Option<Snapshot> {
    assert_eq!(key, "fixture-count");
    let length = LENGTH.load(std::sync::atomic::Ordering::Relaxed);
    (length >= 0).then(|| Snapshot {
        marker: 33,
        items: (0..length as u32).map(|id| Entry { id, title: id.to_string() }).collect(),
    })
}

#[cfg(native_oracle)]
fn main() {
    for length in [-1, 0, 1, 2, 17, 127] {
        LENGTH.store(length, std::sync::atomic::Ordering::Relaxed);
        println!("{}", read_count());
    }
}
