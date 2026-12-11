#[repr(u32)]
pub enum Mode {
    Pending = 7,
    Finished = 4_294_967_295,
}

pub struct Row {
    pub id: u32,
    pub done: bool,
}

pub struct Model {
    pub rows: Vec<Row>,
    pub next_id: u32,
    pub mode: Mode,
}

pub fn advance(fallback: Model, mut current: Model, mut remaining: u32, reject_at: u32) -> Model {
    loop {
        if remaining == 0 {
            return current;
        }
        if current.next_id == reject_at {
            return fallback;
        }
        current.next_id += 1;
        remaining -= 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fallback() -> Model {
        Model {
            rows: vec![],
            next_id: 1,
            mode: Mode::Pending,
        }
    }

    fn current(start: u32) -> Model {
        Model {
            rows: vec![
                Row { id: 0, done: true },
                Row {
                    id: u32::MAX,
                    done: false,
                },
            ],
            next_id: start,
            mode: Mode::Finished,
        }
    }

    #[test]
    fn loop_preserves_rows_and_exact_mode() {
        let result = advance(fallback(), current(41), 2, 90);
        assert_eq!(result.next_id, 43);
        assert_eq!(result.mode as u32, u32::MAX);
        assert_eq!(
            result
                .rows
                .iter()
                .map(|row| (row.id, row.done))
                .collect::<Vec<_>>(),
            [(0, true), (u32::MAX, false)]
        );
    }

    #[test]
    fn guard_selects_original_fallback_after_an_iteration() {
        let result = advance(fallback(), current(41), 2, 42);
        assert_eq!(result.next_id, 1);
        assert_eq!(result.mode as u32, 7);
        assert!(result.rows.is_empty());
    }

    #[test]
    fn completion_does_not_run_another_arithmetic_step() {
        assert_eq!(
            advance(fallback(), current(u32::MAX), 0, 0).next_id,
            u32::MAX
        );
    }

    #[test]
    #[should_panic(expected = "attempt to add with overflow")]
    fn arithmetic_failure_precedes_completion() {
        advance(fallback(), current(u32::MAX), 1, 0);
    }
}
