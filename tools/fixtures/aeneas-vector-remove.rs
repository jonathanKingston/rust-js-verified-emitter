#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Entry {
    pub value: u32,
    pub selected: bool,
}

pub fn remove_at(entries: &mut Vec<Entry>, index: usize) -> Entry {
    entries.remove(index)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    fn rows() -> Vec<Entry> {
        vec![
            Entry { value: 3, selected: false },
            Entry { value: 7, selected: true },
            Entry { value: 9, selected: false },
        ]
    }

    #[test]
    fn returns_original_entry_and_shifts_in_order() {
        let mut entries = rows();
        let backing = entries.as_ptr();
        let capacity = entries.capacity();
        assert_eq!(remove_at(&mut entries, 1), Entry { value: 7, selected: true });
        assert_eq!(entries.iter().map(|item| item.value).collect::<Vec<_>>(), [3, 9]);
        assert_eq!(remove_at(&mut entries, 1).value, 9);
        assert_eq!(remove_at(&mut entries, 0).value, 3);
        assert!(entries.is_empty());
        assert_eq!(entries.as_ptr(), backing);
        assert_eq!(entries.capacity(), capacity);
    }

    #[test]
    fn full_width_failure_leaves_original_storage_and_entries() {
        assert_eq!(usize::BITS, 64);
        let index = usize::try_from(9_007_199_254_740_993u64).unwrap();
        let mut entries = rows();
        let backing = entries.as_ptr();
        let capacity = entries.capacity();
        let mut consumed = false;
        for index in [3, index, usize::MAX] {
            let failure = catch_unwind(AssertUnwindSafe(|| {
                let _ = remove_at(&mut entries, index);
                consumed = true;
            }));
            assert!(failure.is_err());
            assert_eq!(entries, rows());
            assert_eq!(entries.as_ptr(), backing);
            assert_eq!(entries.capacity(), capacity);
        }
        assert!(!consumed);
    }

    #[test]
    fn consumer_failure_keeps_the_completed_removal() {
        let mut entries = rows();
        let backing = entries.as_ptr();
        let failure = catch_unwind(AssertUnwindSafe(|| {
            let removed = remove_at(&mut entries, 0);
            assert_eq!(removed.value, 3);
            std::panic::panic_any(177u32);
        }));
        assert_eq!(*failure.unwrap_err().downcast::<u32>().unwrap(), 177);
        assert_eq!(entries.iter().map(|item| item.value).collect::<Vec<_>>(), [7, 9]);
        assert_eq!(entries.as_ptr(), backing);
    }
}
