pub struct Ticket {
    pub id: u32,
    pub marked: bool,
}

#[inline(never)]
pub fn read_word(items: &Vec<u32>, index: usize, _alternate: usize) -> u32 {
    items[index]
}

#[inline(never)]
pub fn read_ticket(items: &Vec<Ticket>, index: usize) -> Ticket {
    let ticket = &items[index];
    Ticket { id: ticket.id, marked: ticket.marked }
}

pub fn checked_word(items: &Vec<u32>, index: u32, before: u32, after: u32) -> u32 {
    let first = before + 1;
    let value = read_word(items, index as usize, before as usize);
    (value - after) + first
}

pub fn selected_ticket(items: &Vec<Ticket>, index: u32) -> Ticket {
    read_ticket(items, index as usize)
}

// A different SliceIndex instance, even though its receiver is an owned Vec.
pub fn range(items: &Vec<u8>, end: u32) -> bool {
    items[..end as usize].is_empty()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn selects_the_original_element() {
        let values = vec![4, 7, 9];
        assert_eq!(read_word(&values, 1, 0), 7);
        assert_eq!(checked_word(&values, 1, 0, 2), 6);
        let values = vec![Ticket { id: 3, marked: true }, Ticket { id: 5, marked: false }];
        let selected = selected_ticket(&values, 1);
        assert_eq!((selected.id, selected.marked), (5, false));
    }

    #[test]
    #[should_panic(expected = "index out of bounds")]
    fn full_width_index_refuses() {
        assert_eq!(usize::BITS, 64);
        let index = usize::try_from(9_007_199_254_740_993u64).unwrap();
        read_word(&vec![4, 7, 9], index, 1);
    }

    #[test]
    #[should_panic(expected = "attempt to add with overflow")]
    fn earlier_arithmetic_failure_precedes_index() {
        checked_word(&vec![], 0, u32::MAX, 0);
    }

    #[test]
    #[should_panic(expected = "index out of bounds")]
    fn index_failure_precedes_continuation() {
        checked_word(&vec![4], 1, 0, 7);
    }

    #[test]
    #[should_panic(expected = "attempt to subtract with overflow")]
    fn continuation_runs_after_successful_index() {
        checked_word(&vec![4], 0, 0, 7);
    }
}
