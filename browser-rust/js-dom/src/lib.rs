//! Small DOM surface for the Charon LLBC JavaScript backend.

/// A node handle valid within the current browser callback.
pub struct Element {
    raw: u32,
}

/// A browser event scoped to its listener callback.
pub struct Event {
    raw: u32,
}

/// A mouse event, from `Event::dyn_ref_mouse_event`. It shares the event's
/// handle, so it is scoped to the same listener callback.
pub struct MouseEvent {
    raw: u32,
}

/// A keyboard event, from `Event::dyn_ref_keyboard_event`. It shares the
/// event's handle, so it is scoped to the same listener callback.
pub struct KeyboardEvent {
    raw: u32,
}

/// The DOMException a throwing member reported, such as `SyntaxError` for an
/// invalid selector. Other JavaScript errors are not caught.
pub struct DomError {
    pub name: String,
}

/// A live `DOMTokenList`, such as an element's `class_list()`, valid within the
/// current browser callback.
pub struct DomTokenList {
    raw: u32,
}

/// A `Storage` area such as `local_storage()`, valid within the current browser
/// callback.
pub struct Storage {
    raw: u32,
}

/// A static `NodeList`, such as the one `query_selector_all` returns, valid
/// within the current browser callback. Read it by index with `item` or `get`.
pub struct NodeList {
    raw: u32,
}

/// A live `HTMLCollection`, such as an element's `children()`, valid within
/// the current browser callback. Read it by index with `item` or
/// `get_with_index`.
pub struct HtmlCollection {
    raw: u32,
}

/// A `DOMRect`, such as an element's `get_bounding_client_rect()`, valid
/// within the current browser callback.
pub struct DomRect {
    raw: u32,
}

/// A registered listener. Call `remove` to detach it.
pub struct Listener {
    raw: u32,
}

fn optional_element(raw: u32) -> Option<Element> {
    if raw == 0 {
        None
    } else {
        Some(Element { raw })
    }
}

fn optional_mouse_event(raw: u32) -> Option<MouseEvent> {
    if raw == 0 {
        None
    } else {
        Some(MouseEvent { raw })
    }
}

fn optional_storage(raw: u32) -> Option<Storage> {
    if raw == 0 {
        None
    } else {
        Some(Storage { raw })
    }
}

fn optional_keyboard_event(raw: u32) -> Option<KeyboardEvent> {
    if raw == 0 {
        None
    } else {
        Some(KeyboardEvent { raw })
    }
}

include!("webidl.rs");

impl Event {
    pub fn from_host(raw: u32) -> Event {
        Event { raw }
    }
}
