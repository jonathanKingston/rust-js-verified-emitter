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

#[repr(u32)]
enum Filter {
    All = 0,
    Active = 1,
    Completed = 2,
}

fn route(model: &mut Model) {
    let hash = dom::hash();
    let value = hash.as_str();
    let filter = if dom::text_eq(value, "#/active") {
        Filter::Active
    } else if dom::text_eq(value, "#/completed") {
        Filter::Completed
    } else {
        Filter::All
    };
    dispatch(model, 3, filter as u32, "");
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
    listeners.push(root.listen("submit", Action::Submit.code()));
    listeners.push(root.listen("change", Action::Change.code()));
    listeners.push(root.listen("click", Action::Click.code()));
    listeners.push(root.listen("dblclick", Action::DoubleClick.code()));
    listeners.push(root.listen("focusout", Action::FocusOut.code()));
    listeners.push(root.listen("keydown", Action::KeyDown.code()));
    listeners.push(dom::listen_window("hashchange", Action::HashChange.code()));
    App {
        model,
        editing: 0,
        listeners,
    }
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
            app.editing = 0;
            route(&mut app.model);
            apply(app, false);
        }
    }
}

pub fn unmount(app: &mut App) {
    while 0 < app.listeners.len() {
        app.listeners.remove(0).remove();
    }
}
