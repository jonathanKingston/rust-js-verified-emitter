#[path = "llbc_indexed_removal_source_fixture.rs"]
mod model;
use model::{Model, clear_completed, remove, toggle};

struct Element {
    raw: u32,
}
pub struct Event {
    raw: u32,
}
pub struct Frame {
    model: Model,
}

unsafe extern "Rust" {
    safe fn dom_closest(raw: u32, selector: &str) -> u32;
    safe fn dom_get_id(raw: u32) -> u32;
    safe fn dom_checked(raw: u32) -> bool;
}

fn optional_element(raw: u32) -> Option<Element> {
    if raw == 0 {
        None
    } else {
        Some(Element { raw })
    }
}
impl Event {
    fn closest(&self, selector: &str) -> Option<Element> {
        optional_element(dom_closest(self.raw, selector))
    }
}
impl Element {
    fn id(&self) -> u32 {
        dom_get_id(self.raw)
    }
    fn checked(&self) -> bool {
        dom_checked(self.raw)
    }
}
fn matches(event: &Event, selector: &str) -> bool {
    match event.closest(selector) {
        Some(_) => true,
        None => false,
    }
}
fn target_id(event: &Event) -> Option<u32> {
    match event.closest("li[data-id]") {
        Some(node) => {
            let id = node.id();
            if id == 0 { None } else { Some(id) }
        }
        None => None,
    }
}
fn set_all(model: &mut Model, complete: bool) -> bool {
    let mut changed = false;
    let mut i = 0u32;
    while (i as usize) < model.tasks.len() {
        let task = &mut model.tasks[i as usize];
        if task.done != complete {
            task.done = complete;
            changed = true;
        }
        i += 1;
    }
    changed
}
fn apply(frame: &Frame, save: bool) {
    std::hint::black_box((frame.model.tasks.len(), save));
}
pub fn change(frame: &mut Frame, event: &Event) {
    match event.closest(".toggle-all") {
        Some(toggle) => {
            let changed = set_all(&mut frame.model, toggle.checked());
            apply(frame, changed);
            return;
        }
        None => {}
    }
    if matches(event, ".toggle") {
        let changed = match target_id(event) {
            Some(id) => toggle(&mut frame.model, id),
            None => false,
        };
        apply(frame, changed);
    }
}
pub fn click(frame: &mut Frame, event: &Event) {
    if matches(event, ".clear-completed") {
        let changed = clear_completed(&mut frame.model);
        apply(frame, changed);
    } else if matches(event, ".destroy") {
        let changed = match target_id(event) {
            Some(id) => remove(&mut frame.model, id),
            None => false,
        };
        apply(frame, changed);
    }
}
