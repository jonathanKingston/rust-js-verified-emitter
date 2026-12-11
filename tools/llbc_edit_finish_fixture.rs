#![allow(dead_code)]

#[cfg(not(test))]
unsafe extern "Rust" {
    safe fn look(raw: u32, selector: &str) -> u32;
    safe fn read_id(raw: u32) -> u32;
    safe fn read_text(raw: u32) -> String;
}

struct Element {
    raw: u32,
}
pub struct Input {
    raw: u32,
}
pub struct Panel {
    pub edit_key: Option<u32>,
    pub state: State,
}
pub struct State {
    id: u32,
    title: String,
}

impl Input {
    fn lookup(&self, selector: &str) -> Option<Element> {
        optional_element(look(self.raw, selector))
    }
}
impl Element {
    fn id(&self) -> u32 {
        read_id(self.raw)
    }
    fn text(&self) -> String {
        read_text(self.raw)
    }
}
fn optional_element(raw: u32) -> Option<Element> {
    if raw == 0 {
        None
    } else {
        Some(Element { raw })
    }
}
fn looked_up_id(event: &Input) -> Option<u32> {
    match event.lookup(".row") {
        Some(node) => {
            let id = node.id();
            if id == 0 { None } else { Some(id) }
        }
        None => None,
    }
}
fn edit(state: &mut State, id: u32, text: &str) -> bool {
    #[cfg(test)]
    effects::trace("edit");
    if state.id != id {
        return false;
    }
    state.title = String::from(text);
    true
}
fn refresh(panel: &Panel, persist: bool) {
    #[cfg(test)]
    effects::trace(if persist { "persist" } else { "refresh" });
    std::hint::black_box((panel, persist));
}

pub fn finalize(panel: &mut Panel, input: &Input, save: bool) {
    let id = match panel.edit_key {
        Some(id) => id,
        None => return,
    };
    let same_row = match looked_up_id(input) {
        Some(target) => target == id,
        None => false,
    };
    if !same_row {
        return;
    }
    match input.lookup(".finish 🦀") {
        Some(field) => {
            panel.edit_key = None;
            let mut changed = false;
            if save {
                let title = field.text();
                changed = edit(&mut panel.state, id, title.as_str());
            }
            refresh(panel, changed);
        }
        None => {}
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
        pub(super) static CASE: Cell<(u32,u32,Option<&'static str>)> = const { Cell::new((0,0,None)) };
    }
    #[derive(Debug)]
    struct Original;
    pub(super) fn trace(event: &'static str) {
        TRACE.with(|list| list.borrow_mut().push(event));
        if CASE.get().2 == Some(event) {
            panic_any(Original);
        }
    }
    #[test]
    fn native_finish() {
        for (old, target, field, save, fail, now, events) in [
            (None, 9, 31, true, None, None, &[][..]),
            (Some(9), 0, 31, true, None, Some(9), &["row", "id"]),
            (Some(9), 7, 31, true, None, Some(9), &["row", "id"]),
            (Some(9), 9, 0, true, None, Some(9), &["row", "id", "finish"]),
            (
                Some(9),
                9,
                31,
                false,
                None,
                None,
                &["row", "id", "finish", "refresh"],
            ),
            (
                Some(9),
                9,
                31,
                true,
                None,
                None,
                &["row", "id", "finish", "value", "edit", "persist"],
            ),
            (
                Some(9),
                9,
                31,
                true,
                Some("finish"),
                Some(9),
                &["row", "id", "finish"],
            ),
            (
                Some(9),
                9,
                31,
                true,
                Some("value"),
                None,
                &["row", "id", "finish", "value"],
            ),
            (
                Some(9),
                9,
                31,
                true,
                Some("edit"),
                None,
                &["row", "id", "finish", "value", "edit"],
            ),
            (
                Some(9),
                9,
                31,
                true,
                Some("persist"),
                None,
                &["row", "id", "finish", "value", "edit", "persist"],
            ),
        ] {
            CASE.set((target, field, fail));
            TRACE.with(|list| list.borrow_mut().clear());
            let mut panel = Panel {
                edit_key: old,
                state: State {
                    id: 9,
                    title: "old".into(),
                },
            };
            let result = catch_unwind(AssertUnwindSafe(|| {
                finalize(&mut panel, &Input { raw: 17 }, save)
            }));
            assert_eq!(result.is_err(), fail.is_some());
            if let Err(payload) = result {
                assert!(payload.is::<Original>());
            }
            assert_eq!(panel.edit_key, now);
            assert_eq!(
                panel.state.title,
                if events.contains(&"persist") {
                    "new"
                } else {
                    "old"
                }
            );
            assert_eq!(TRACE.with(|list| list.borrow().clone()), events);
        }
    }
}

#[cfg(test)]
fn look(raw: u32, selector: &str) -> u32 {
    assert_eq!(raw, 17);
    if selector == ".row" {
        effects::trace("row");
        1
    } else {
        assert_eq!(selector, ".finish 🦀");
        effects::trace("finish");
        effects::CASE.get().1
    }
}
#[cfg(test)]
fn read_id(raw: u32) -> u32 {
    assert_eq!(raw, 1);
    effects::trace("id");
    effects::CASE.get().0
}
#[cfg(test)]
fn read_text(raw: u32) -> String {
    assert_eq!(raw, 31);
    effects::trace("value");
    "new".into()
}
