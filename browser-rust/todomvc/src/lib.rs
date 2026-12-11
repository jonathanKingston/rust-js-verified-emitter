// The standalone model also exports a numeric replay API.
mod json;
#[allow(dead_code)]
#[path = "../../../src/todo.rs"]
mod todo;
mod view;

use js_dom::{self as dom, Element, Event, Listener, Storage};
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
    listeners: Vec<Listener>,
}

/// Stable numeric codes shared with browser listener registration.
#[repr(u32)]
enum Action {
    Submit = 0,
    Change = 1,
    Click = 2,
    DoubleClick = 3,
    FocusOut = 4,
    KeyDown = 5,
    HashChange = 6,
}

impl Action {
    const SUBMIT: u32 = Self::Submit as u32;
    const CHANGE: u32 = Self::Change as u32;
    const CLICK: u32 = Self::Click as u32;
    const DOUBLE_CLICK: u32 = Self::DoubleClick as u32;
    const FOCUS_OUT: u32 = Self::FocusOut as u32;
    const KEY_DOWN: u32 = Self::KeyDown as u32;
    const HASH_CHANGE: u32 = Self::HashChange as u32;

    fn code(self) -> u32 {
        self as u32
    }
}

impl TryFrom<u32> for Action {
    type Error = ();

    fn try_from(code: u32) -> Result<Self, Self::Error> {
        match code {
            Self::SUBMIT => Ok(Self::Submit),
            Self::CHANGE => Ok(Self::Change),
            Self::CLICK => Ok(Self::Click),
            Self::DOUBLE_CLICK => Ok(Self::DoubleClick),
            Self::FOCUS_OUT => Ok(Self::FocusOut),
            Self::KEY_DOWN => Ok(Self::KeyDown),
            Self::HASH_CHANGE => Ok(Self::HashChange),
            _ => Err(()),
        }
    }
}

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
    app.listeners
        .push(root.listen("submit", Action::Submit.code()));
    app.listeners
        .push(root.listen("change", Action::Change.code()));
    app.listeners
        .push(root.listen("click", Action::Click.code()));
    app.listeners
        .push(root.listen("dblclick", Action::DoubleClick.code()));
    app.listeners
        .push(root.listen("focusout", Action::FocusOut.code()));
    app.listeners
        .push(root.listen("keydown", Action::KeyDown.code()));
    app.listeners
        .push(dom::listen_window("hashchange", Action::HashChange.code()));
    app
}

pub fn on_event(app: &mut App, code: u32, handle: u32) {
    let event = Event::from_host(handle);
    let Ok(action) = Action::try_from(code) else {
        return;
    };

    match action {
        Action::Submit => add(app, &event),
        Action::Change => change(app, &event),
        Action::Click => click(app, &event),
        Action::DoubleClick => begin_edit(app, &event),
        Action::FocusOut => finish_edit(app, &event, true),
        Action::KeyDown => keyboard(app, &event),
        Action::HashChange => {
            app.editing = None;
            route(&mut app.model);
            apply(app, false);
        }
    }
}

#[expect(
    clippy::len_zero,
    reason = "Vec::is_empty is outside the emitter subset"
)]
pub fn unmount(app: &mut App) {
    while 0 < app.listeners.len() {
        app.listeners.remove(0).remove();
    }
}
