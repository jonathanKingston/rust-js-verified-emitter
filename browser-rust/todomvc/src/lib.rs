// The standalone model also exports a numeric replay API.
mod json;
#[allow(dead_code)]
#[path = "../../../src/todo.rs"]
mod todo;
mod view;

use js_dom::{self as dom, Element, Event, Function, Storage};
use json::{decode, encode};
use todo::{
    Filter, Model, clear_completed, edit, new_model, restore, set_all, set_filter, snapshot,
};

fn storage_key() -> &'static str {
    "todos-rust-llbc"
}

pub struct App {
    model: Model,
    editing: Option<u32>,
    listeners: Vec<Function>,
}

js_dom::callbacks!(App);

fn route(model: &mut Model) {
    // An unreadable location shows every task.
    let filter = match dom::hash() {
        Ok(hash) => {
            let value = hash.as_str();
            if dom::text_eq(value, "#/active") {
                Filter::Active
            } else if dom::text_eq(value, "#/completed") {
                Filter::Completed
            } else {
                Filter::All
            }
        }
        Err(_) => Filter::All,
    };
    set_filter(model, filter);
}

/// `localStorage`, or `None` where the browser withholds it.
#[expect(
    clippy::manual_unwrap_or_default,
    reason = "Result::unwrap_or_default is outside the emitter subset"
)]
fn storage() -> Option<Storage> {
    match dom::local_storage() {
        Ok(storage) => storage,
        Err(_) => None,
    }
}

/// Read the saved tasks. Unavailable storage or an unreadable snapshot starts
/// an empty list.
#[expect(
    clippy::manual_unwrap_or_default,
    reason = "Result::unwrap_or_default is outside the emitter subset"
)]
fn load() -> Model {
    let text = match storage() {
        Some(storage) => match storage.get_item(storage_key()) {
            Ok(text) => text,
            Err(_) => None,
        },
        None => None,
    };
    let saved = match text {
        Some(text) => decode(text.as_str()),
        None => None,
    };
    match saved {
        Some(saved) => restore(&saved),
        None => new_model(),
    }
}

/// Save the tasks. A storage error, such as a full quota, leaves the current
/// session usable.
#[expect(
    clippy::single_match,
    reason = "Charon lowers if let to an Option switch with a fallback, outside the emitter subset"
)]
fn save(model: &Model) {
    match storage() {
        Some(storage) => {
            let text = encode(&snapshot(model));
            match storage.set_item(storage_key(), text.as_str()) {
                Ok(()) => {}
                Err(_) => {}
            }
        }
        None => {}
    }
}

fn apply(app: &App, save_tasks: bool) {
    if save_tasks {
        save(&app.model);
    }
    view::render(&app.model, &app.editing);
}

/// Every selector here is a literal, so a selector error would be a bug in
/// this file. Treat it as no match rather than stopping the event.
#[expect(
    clippy::manual_unwrap_or_default,
    reason = "Result::unwrap_or_default is outside the emitter subset"
)]
fn closest(event: &Event, selector: &str) -> Option<Element> {
    match event.closest(selector) {
        Ok(found) => found,
        Err(_) => None,
    }
}

fn target_id(event: &Event) -> Option<u32> {
    match closest(event, "li[data-id]") {
        Some(node) => {
            let id = node.data_id();
            if id == 0 { None } else { Some(id) }
        }
        None => None,
    }
}

#[expect(
    clippy::redundant_pattern_matching,
    reason = "Option::is_some is outside the emitter subset"
)]
fn matches(event: &Event, selector: &str) -> bool {
    match closest(event, selector) {
        Some(_) => true,
        None => false,
    }
}

fn add(app: &mut App, event: &Event) {
    event.prevent_default();
    let field = view::required(".new-todo");
    let title = field.value();
    let changed = todo::add(&mut app.model, title.as_str());
    if changed {
        field.set_value("");
        apply(app, true);
    }
}

#[expect(
    clippy::single_match,
    reason = "Charon lowers if let to an Option switch with a fallback, outside the emitter subset"
)]
fn change(app: &mut App, event: &Event) {
    match closest(event, ".toggle-all") {
        Some(toggle) => {
            let changed = set_all(&mut app.model, toggle.checked());
            apply(app, changed);
            return;
        }
        None => {}
    }
    if matches(event, ".toggle") {
        let changed = match target_id(event) {
            Some(id) => todo::toggle(&mut app.model, id),
            None => false,
        };
        apply(app, changed);
    }
}

fn click(app: &mut App, event: &Event) {
    if matches(event, ".clear-completed") {
        let changed = clear_completed(&mut app.model);
        apply(app, changed);
    } else if matches(event, ".destroy") {
        let changed = match target_id(event) {
            Some(id) => todo::remove(&mut app.model, id),
            None => false,
        };
        apply(app, changed);
    }
}

fn begin_edit(app: &mut App, event: &Event) {
    if matches(event, ".todo-list label") {
        app.editing = target_id(event);
        apply(app, false);
    }
}

#[expect(
    clippy::single_match,
    reason = "Charon lowers if let to an Option switch with a fallback, outside the emitter subset"
)]
fn finish_edit(app: &mut App, event: &Event, save: bool) {
    let id = match app.editing {
        Some(id) => id,
        None => return,
    };
    let same_row = match target_id(event) {
        Some(target) => target == id,
        None => false,
    };
    if !same_row {
        return;
    }
    match closest(event, ".edit") {
        Some(field) => {
            app.editing = None;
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

#[expect(
    clippy::redundant_pattern_matching,
    reason = "Option::is_some is outside the emitter subset"
)]
fn keyboard(app: &mut App, event: &Event) {
    let editing = match app.editing {
        Some(_) => true,
        None => false,
    };
    if editing && matches(event, ".edit") {
        let key = match event.dyn_ref_keyboard_event() {
            Some(keyboard) => keyboard.key(),
            None => return,
        };
        if dom::text_eq(key.as_str(), "Enter") {
            event.prevent_default();
            finish_edit(app, event, true);
        } else if dom::text_eq(key.as_str(), "Escape") {
            event.prevent_default();
            finish_edit(app, event, false);
        }
    }
}

fn on_submit(app: &mut App, event: Event) {
    add(app, &event);
}

fn on_change(app: &mut App, event: Event) {
    change(app, &event);
}

fn on_click(app: &mut App, event: Event) {
    click(app, &event);
}

fn on_double_click(app: &mut App, event: Event) {
    begin_edit(app, &event);
}

fn on_focus_out(app: &mut App, event: Event) {
    finish_edit(app, &event, true);
}

fn on_key_down(app: &mut App, event: Event) {
    keyboard(app, &event);
}

fn on_hash_change(app: &mut App, _event: Event) {
    app.editing = None;
    route(&mut app.model);
    apply(app, false);
}

fn window() -> dom::Window {
    match dom::window() {
        Some(window) => window,
        None => panic!("Missing browser window"),
    }
}

/// Listen on `.todoapp`, keeping the function so `unmount` can remove it.
fn listen(app: &mut App, root: &Element, kind: &str, handler: fn(&mut App, Event)) {
    let listener = event_function(handler);
    view::done(root.add_event_listener_with_callback(kind, &listener));
    app.listeners.push(listener);
}

pub fn mount() -> App {
    let mut app = App {
        model: load(),
        editing: None,
        listeners: Vec::new(),
    };
    route(&mut app.model);
    view::install();
    apply(&app, false);
    view::done(view::required(".new-todo").focus());
    let root = view::required(".todoapp");
    listen(&mut app, &root, "submit", on_submit);
    listen(&mut app, &root, "change", on_change);
    listen(&mut app, &root, "click", on_click);
    listen(&mut app, &root, "dblclick", on_double_click);
    listen(&mut app, &root, "focusout", on_focus_out);
    listen(&mut app, &root, "keydown", on_key_down);
    let hash_change = event_function(on_hash_change);
    view::done(window().add_event_listener_with_callback("hashchange", &hash_change));
    app.listeners.push(hash_change);
    app
}

fn unlisten(app: &mut App, root: &Element, kind: &str) {
    let listener = app.listeners.remove(0);
    view::done(root.remove_event_listener_with_callback(kind, &listener));
}

/// Remove the listeners in the order `mount` added them.
pub fn unmount(app: &mut App) {
    let root = view::required(".todoapp");
    unlisten(app, &root, "submit");
    unlisten(app, &root, "change");
    unlisten(app, &root, "click");
    unlisten(app, &root, "dblclick");
    unlisten(app, &root, "focusout");
    unlisten(app, &root, "keydown");
    let hash_change = app.listeners.remove(0);
    view::done(window().remove_event_listener_with_callback("hashchange", &hash_change));
}
