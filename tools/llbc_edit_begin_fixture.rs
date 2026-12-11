use std::{
    cell::RefCell,
    panic::{AssertUnwindSafe, catch_unwind},
};

pub struct Panel {
    pub edit_key: Option<u32>,
    pub trace: RefCell<Vec<&'static str>>,
    pub fail_apply: bool,
}

pub struct Input {
    pub matched: bool,
    pub id: Option<u32>,
    pub fail_at: &'static str,
    pub trace: RefCell<Vec<&'static str>>,
}

fn selector(input: &Input, text: &str) -> bool {
    assert_eq!(text, ".fixture label \u{1f980}");
    input.trace.borrow_mut().push("selector");
    assert_ne!(input.fail_at, "selector");
    input.matched
}

fn lookup(input: &Input) -> Option<u32> {
    input.trace.borrow_mut().push("lookup");
    assert_ne!(input.fail_at, "lookup");
    input.id
}

fn consume(panel: &Panel, persist: bool) {
    assert!(!persist);
    panel.trace.borrow_mut().push("consume");
    assert!(!panel.fail_apply);
}

pub fn select(panel: &mut Panel, input: &Input) {
    if selector(input, ".fixture label \u{1f980}") {
        panel.edit_key = lookup(input);
        consume(panel, false);
    }
}

pub fn text_view(value: &String) -> &str {
    value.as_str()
}

#[test]
fn native_schedule() {
    for (matched, id, fail_at, fail_apply, after, input_events, apply_called) in [
        (
            false,
            Some(7),
            "",
            false,
            Some(5),
            &(["selector"])[..],
            false,
        ),
        (
            true,
            Some(7),
            "",
            false,
            Some(7),
            &(["selector", "lookup"])[..],
            true,
        ),
        (
            true,
            None,
            "",
            false,
            None,
            &(["selector", "lookup"])[..],
            true,
        ),
        (
            true,
            Some(7),
            "selector",
            false,
            Some(5),
            &(["selector"])[..],
            false,
        ),
        (
            true,
            Some(7),
            "lookup",
            false,
            Some(5),
            &(["selector", "lookup"])[..],
            false,
        ),
        (
            true,
            Some(7),
            "",
            true,
            Some(7),
            &(["selector", "lookup"])[..],
            true,
        ),
    ] {
        let mut app = Panel {
            edit_key: Some(5),
            trace: RefCell::new(Vec::new()),
            fail_apply,
        };
        let event = Input {
            matched,
            id,
            fail_at,
            trace: RefCell::new(Vec::new()),
        };
        let result = catch_unwind(AssertUnwindSafe(|| select(&mut app, &event)));
        assert_eq!(result.is_err(), !fail_at.is_empty() || fail_apply);
        assert_eq!(app.edit_key, after);
        assert_eq!(event.trace.into_inner(), input_events);
        assert_eq!(
            app.trace.into_inner(),
            if apply_called {
                vec!["consume"]
            } else {
                vec![]
            }
        );
    }
}
