pub struct Entry {
    key: u32,
    selected: bool,
}

pub struct Collection {
    entries: Vec<Entry>,
}

// Keep the inherited standard readonly Index item in the extracted worklist.
pub fn key_at(collection: &Collection, index: usize) -> u32 {
    collection.entries[index].key
}

pub fn set_all(collection: &mut Collection, selected: bool) -> bool {
    let mut changed = false;
    let mut index = 0_u32;
    while (index as usize) < collection.entries.len() {
        let entry = &mut collection.entries[index as usize];
        if entry.selected != selected {
            entry.selected = selected;
            changed = true;
        }
        index += 1;
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reports_writes_once_and_handles_empty_input() {
        let mut collection = Collection {
            entries: Vec::new(),
        };
        assert!(!set_all(&mut collection, true));
        collection.entries.push(Entry {
            key: 7,
            selected: false,
        });
        collection.entries.push(Entry {
            key: 21,
            selected: true,
        });
        assert!(set_all(&mut collection, true));
        assert!(collection.entries.iter().all(|entry| entry.selected));
        assert!(!set_all(&mut collection, true));
        assert!(set_all(&mut collection, false));
        assert_eq!(key_at(&collection, 1), 21);
        assert!(collection.entries.iter().all(|entry| !entry.selected));
    }
}
