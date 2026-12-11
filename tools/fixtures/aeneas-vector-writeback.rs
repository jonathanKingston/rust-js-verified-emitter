pub struct Task {
    pub id: u32,
    pub done: bool,
}

#[inline(never)]
pub fn update(items: &mut Vec<Task>, index: usize, before: u32, completed: bool) -> u32 {
    let task = &mut items[index];
    let done = if task.done != completed {
        completed
    } else {
        task.done
    };
    let next = before + 1;
    task.done = done;
    next
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tasks() -> Vec<Task> {
        vec![Task { id: 3, done: false }, Task { id: 5, done: false }]
    }

    #[test]
    fn selects_the_original_element_and_preserves_its_other_fields() {
        let mut items = tasks();
        assert_eq!(update(&mut items, 1, 7, true), 8);
        assert_eq!(update(&mut items, 1, 8, true), 9);
        assert_eq!(
            items
                .iter()
                .map(|task| (task.id, task.done))
                .collect::<Vec<_>>(),
            [(3, false), (5, true)]
        );
    }

    #[test]
    #[should_panic(expected = "index out of bounds")]
    fn checks_the_full_width_index_before_overflow() {
        assert_eq!(usize::BITS, 64);
        let index = usize::try_from(9_007_199_254_740_993u64).unwrap();
        update(&mut tasks(), index, u32::MAX, true);
    }

    #[test]
    fn overflow_leaves_the_previous_successful_update_in_place() {
        let mut items = tasks();
        update(&mut items, 0, 0, true);
        let failure = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            update(&mut items, 1, u32::MAX, true)
        }));
        assert!(failure.is_err());
        assert_eq!(
            items
                .iter()
                .map(|task| (task.id, task.done))
                .collect::<Vec<_>>(),
            [(3, true), (5, false)]
        );
    }
}
