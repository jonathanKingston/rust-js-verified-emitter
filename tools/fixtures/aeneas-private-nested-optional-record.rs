pub struct SavedTask {
    pub id: u32,
    pub completed: bool,
    pub title: String,
}

pub struct Header {
    pub version: u32,
    pub next_id: u32,
}

pub struct Snapshot {
    pub header: Header,
    pub tasks: Vec<SavedTask>,
}

#[inline(never)]
pub fn save(present: bool, version: u32, next_id: u32, tasks: Vec<SavedTask>) -> Option<Snapshot> {
    if present {
        Some(Snapshot {
            header: Header { version, next_id },
            tasks,
        })
    } else {
        None
    }
}

pub fn select(present: bool, tasks: Vec<SavedTask>, index: u32, fallback: u32) -> u32 {
    match save(present, 1, 7, tasks) {
        Some(snapshot) => snapshot.tasks[index as usize].id,
        None => fallback,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tasks() -> Vec<SavedTask> {
        vec![
            SavedTask {
                id: 0,
                completed: false,
                title: String::new(),
            },
            SavedTask {
                id: u32::MAX,
                completed: true,
                title: String::from("é\0🦀"),
            },
        ]
    }

    #[test]
    fn preserves_payload_and_vector_order() {
        let snapshot = save(true, 1, u32::MAX, tasks()).unwrap();
        assert_eq!(
            (snapshot.header.version, snapshot.header.next_id),
            (1, u32::MAX)
        );
        assert_eq!(snapshot.tasks[0].id, 0);
        assert_eq!(snapshot.tasks[1].id, u32::MAX);
        assert!(snapshot.tasks[1].completed);
        assert_eq!(snapshot.tasks[1].title.as_bytes(), "é\0🦀".as_bytes());
        assert_eq!(select(true, tasks(), 0, 99), 0);
    }

    #[test]
    fn absent_snapshot_skips_the_index() {
        assert_eq!(select(false, vec![], 0, 99), 99);
    }

    #[test]
    #[should_panic(expected = "index out of bounds")]
    fn empty_present_snapshot_checks_the_index() {
        select(true, vec![], 0, 99);
    }
}
