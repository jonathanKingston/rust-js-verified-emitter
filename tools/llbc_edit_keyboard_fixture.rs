#![allow(dead_code)]

#[cfg(not(test))]
unsafe extern "Rust" {
    safe fn key_from(raw: u32) -> String;
    safe fn prevent_for(raw: u32);
    safe fn compare_words(left: &str, right: &str) -> bool;
}

pub struct State {
    pub active: Option<u32>,
    pub saves: Vec<bool>,
}
pub struct Input {
    raw: u32,
}
impl Input {
    fn read(&self) -> String {
        key_from(self.raw)
    }
    fn prevent(&self) {
        prevent_for(self.raw);
    }
}
fn compare(left: &str, right: &str) -> bool {
    compare_words(left, right)
}
fn inside(input: &Input, selector: &str) -> bool {
    #[cfg(test)]
    effects::trace("match");
    input.raw != 0 && selector == ".key 🦀"
}
fn finalize(state: &mut State, _input: &Input, save: bool) {
    #[cfg(test)]
    effects::trace(if save { "save" } else { "cancel" });
    state.saves.push(save);
}

pub fn handle(state: &mut State, input: &Input) {
    let editing = match state.active {
        Some(_) => true,
        None => false,
    };
    if editing && inside(input, ".key 🦀") {
        let key = input.read();
        if compare(key.as_str(), "Apply") {
            input.prevent();
            finalize(state, input, true);
        } else if compare(key.as_str(), "Cancel") {
            input.prevent();
            finalize(state, input, false);
        }
    }
}

#[cfg(test)]
mod effects {
    use super::*;
    use std::{
        cell::{Cell, RefCell},
        panic::{AssertUnwindSafe, catch_unwind, panic_any},
    };
    thread_local! {
        static TRACE: RefCell<Vec<&'static str>> = const { RefCell::new(Vec::new()) };
        pub(super) static CASE: Cell<(&'static str,Option<&'static str>)> = const { Cell::new(("",None)) };
    }
    #[derive(Debug)]
    struct Original;
    pub(super) fn trace(name: &'static str) {
        TRACE.with(|events| events.borrow_mut().push(name));
        if CASE.get().1 == Some(name) {
            panic_any(Original);
        }
    }
    #[test]
    fn native_keyboard() {
        for (active, raw, key, fail, expected, saved) in [
            (None, 77, "Apply", None, &[][..], None),
            (Some(0), 0, "Apply", None, &["match"], None),
            (
                Some(3),
                77,
                "Apply",
                None,
                &["match", "get", "cmp_apply", "prevent", "save"],
                Some(true),
            ),
            (
                Some(6),
                77,
                "Cancel",
                None,
                &[
                    "match",
                    "get",
                    "cmp_apply",
                    "cmp_cancel",
                    "prevent",
                    "cancel",
                ],
                Some(false),
            ),
            (
                Some(6),
                77,
                "Other",
                None,
                &["match", "get", "cmp_apply", "cmp_cancel"],
                None,
            ),
            (Some(6), 77, "Apply", Some("get"), &["match", "get"], None),
            (
                Some(6),
                77,
                "Apply",
                Some("cmp_apply"),
                &["match", "get", "cmp_apply"],
                None,
            ),
            (
                Some(6),
                77,
                "Cancel",
                Some("cmp_cancel"),
                &["match", "get", "cmp_apply", "cmp_cancel"],
                None,
            ),
            (
                Some(6),
                77,
                "Apply",
                Some("prevent"),
                &["match", "get", "cmp_apply", "prevent"],
                None,
            ),
            (
                Some(6),
                77,
                "Cancel",
                Some("cancel"),
                &[
                    "match",
                    "get",
                    "cmp_apply",
                    "cmp_cancel",
                    "prevent",
                    "cancel",
                ],
                None,
            ),
        ] {
            let mut model = State {
                active,
                saves: vec![],
            };
            CASE.set((key, fail));
            TRACE.with(|events| events.borrow_mut().clear());
            let result = catch_unwind(AssertUnwindSafe(|| handle(&mut model, &Input { raw })));
            assert_eq!(result.is_err(), fail.is_some());
            if let Err(original) = result {
                assert!(original.is::<Original>());
            }
            assert_eq!(model.saves, Vec::from_iter(saved));
            assert_eq!(TRACE.with(|events| events.borrow().clone()), expected);
        }
    }
}
#[cfg(test)]
fn key_from(raw: u32) -> String {
    assert_eq!(raw, 77);
    effects::trace("get");
    effects::CASE.get().0.into()
}
#[cfg(test)]
fn prevent_for(raw: u32) {
    assert_eq!(raw, 77);
    effects::trace("prevent");
}
#[cfg(test)]
fn compare_words(left: &str, right: &str) -> bool {
    effects::trace(match right {
        "Apply" => "cmp_apply",
        "Cancel" => "cmp_cancel",
        _ => unreachable!(),
    });
    left == right
}
