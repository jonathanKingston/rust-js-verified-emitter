pub struct Entry {
    pub id: u32,
    pub completed: bool,
    pub title: String,
}

pub struct Snapshot {
    pub tasks: Vec<Entry>,
}
unsafe extern "Rust" {
    pub safe fn open_snapshot(key: &str) -> Option<Snapshot>;
}

pub fn title_at(index: u32) -> String {
    match open_snapshot("indexed-text") {
        Some(snapshot) => selected(&snapshot, index),
        None => String::from("missing"),
    }
}

fn selected(snapshot: &Snapshot, index: u32) -> String {
    let item = &snapshot.tasks[index as usize];
    let title = item.title.as_str().trim();
    if item.id == 0 || title.is_empty() {
        return String::from("blank");
    }
    if item.completed {
        String::from(title)
    } else {
        String::from("active")
    }
}

// Retain the compiler-generated Entry destructor for wire cleanup.
pub fn preserve_element_drop(_entry: Entry) {}

#[cfg(native_oracle)]
static PRESENT_LENGTH: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(0);

#[cfg(native_oracle)]
#[unsafe(export_name = "open_snapshot")]
pub fn oracle_open(key: &str) -> Option<Snapshot> {
    assert_eq!(key, "indexed-text");
    let length = PRESENT_LENGTH.load(std::sync::atomic::Ordering::Relaxed);
    (length >= 0).then(|| Snapshot {
        tasks: [
            (0, true, "never kept"),
            (1, true, "\u{0085}\u{2003}"),
            (2, true, "\u{0085}😀\0\u{feff}\u{2003}"),
            (3, false, "  task  "),
        ][..length as usize]
            .iter()
            .map(|&(id, completed, title)| Entry {
                id,
                completed,
                title: title.into(),
            })
            .collect(),
    })
}

#[cfg(native_oracle)]
fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [length, index] = args.as_slice() else {
        panic!("expected LENGTH INDEX");
    };
    let index: u32 = index.parse().unwrap();
    PRESENT_LENGTH.store(
        length.parse().unwrap(),
        std::sync::atomic::Ordering::Relaxed,
    );
    std::panic::set_hook(Box::new(|_| {}));
    match std::panic::catch_unwind(|| title_at(index)) {
        Ok(title) => {
            print!("ok:");
            for byte in title.as_bytes() {
                print!("{byte:02x}");
            }
            println!();
        }
        Err(_) => println!("bounds"),
    }
}
