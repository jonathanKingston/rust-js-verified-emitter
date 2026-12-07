#[path = "../../../src/todo.rs"]
mod todo;
mod view;

use js_dom::{self as dom, Event, Listener};
use todo::{
    Model, Snapshot, clear_completed, dispatch, edit, new_model, restore, set_all, snapshot,
};

unsafe extern "Rust" {
    safe fn dom_read_json(key: &str) -> Option<Snapshot>;
    safe fn dom_write_json(key: &str, value: &Snapshot);
}

pub struct App {
    model: Model,
    editing: u32,
    listeners: Vec<Listener>,
}

fn route(model: &mut Model) {
    let hash = dom::hash();
    let value = hash.as_str();
    let filter = if dom::text_eq(value, "#/active") {
        1
    } else if dom::text_eq(value, "#/completed") {
        2
    } else {
        0
    };
    dispatch(model, 3, filter, "");
}

fn apply(app: &App, save: bool) {
    if save {
        dom_write_json("todos-rust-llbc", &snapshot(&app.model));
    }
    view::render(&app.model, app.editing);
}

fn target_id(event: &Event) -> u32 {
    match event.closest("li[data-id]") {
        Some(node) => node.id(),
        None => 0,
    }
}

fn matches(event: &Event, selector: &str) -> bool {
    match event.closest(selector) {
        Some(_) => true,
        None => false,
    }
}

fn add(app: &mut App, event: &Event) {
    event.prevent_default();
    let field = view::required(".new-todo");
    let title = field.value();
    let changed = dispatch(&mut app.model, 0, 0, title.as_str());
    if changed {
        field.set_value("");
        apply(app, true);
    }
}

fn change(app: &mut App, event: &Event) {
    match event.closest(".toggle-all") {
        Some(toggle) => {
            let changed = set_all(&mut app.model, toggle.checked());
            apply(app, changed);
            return;
        }
        None => {}
    }
    if matches(event, ".toggle") {
        let changed = dispatch(&mut app.model, 1, target_id(event), "");
        apply(app, changed);
    }
}

fn click(app: &mut App, event: &Event) {
    if matches(event, ".clear-completed") {
        let changed = clear_completed(&mut app.model);
        apply(app, changed);
    } else if matches(event, ".destroy") {
        let changed = dispatch(&mut app.model, 2, target_id(event), "");
        apply(app, changed);
    }
}

fn begin_edit(app: &mut App, event: &Event) {
    if matches(event, ".todo-list label") {
        app.editing = target_id(event);
        apply(app, false);
    }
}

fn finish_edit(app: &mut App, event: &Event, save: bool) {
    if app.editing == 0 || target_id(event) != app.editing {
        return;
    }
    let id = app.editing;
    match event.closest(".edit") {
        Some(field) => {
            app.editing = 0;
            let mut changed = false;
            if save {
                let title = field.value();
                changed = edit(&mut app.model, id, title.as_str());
            }
            apply(app, changed);
        }
        None => {}
    }
}

fn keyboard(app: &mut App, event: &Event) {
    if app.editing != 0 && matches(event, ".edit") {
        let key = event.key();
        if dom::text_eq(key.as_str(), "Enter") {
            event.prevent_default();
            finish_edit(app, event, true);
        } else if dom::text_eq(key.as_str(), "Escape") {
            event.prevent_default();
            finish_edit(app, event, false);
        }
    }
}

pub fn mount() -> App {
    let mut model = match dom_read_json("todos-rust-llbc") {
        Some(saved) => restore(&saved),
        None => new_model(),
    };
    route(&mut model);
    view::install();
    view::render(&model, 0);
    view::required(".new-todo").focus();
    let root = view::required(".todoapp");
    let mut listeners = Vec::new();
    listeners.push(root.listen("submit", 0));
    listeners.push(root.listen("change", 1));
    listeners.push(root.listen("click", 2));
    listeners.push(root.listen("dblclick", 3));
    listeners.push(root.listen("focusout", 4));
    listeners.push(root.listen("keydown", 5));
    listeners.push(dom::listen_window("hashchange", 6));
    App {
        model,
        editing: 0,
        listeners,
    }
}

pub fn on_event(app: &mut App, action: u32, handle: u32) {
    let event = Event::from_host(handle);
    match action {
        0 => add(app, &event),
        1 => change(app, &event),
        2 => click(app, &event),
        3 => begin_edit(app, &event),
        4 => finish_edit(app, &event, true),
        5 => keyboard(app, &event),
        6 => {
            app.editing = 0;
            route(&mut app.model);
            apply(app, false);
        }
        _ => {}
    }
}

pub fn unmount(app: &mut App) {
    while 0 < app.listeners.len() {
        app.listeners.remove(0).remove();
    }
}
