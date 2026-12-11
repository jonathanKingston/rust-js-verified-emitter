//! Small DOM surface for the Charon LLBC JavaScript backend.

/// A node handle valid within the current browser callback.
pub struct Element {
    raw: u32,
}

/// A browser event scoped to its listener callback.
pub struct Event {
    raw: u32,
}

/// A live `DOMTokenList`, such as an element's `class_list()`, valid within the
/// current browser callback.
pub struct DomTokenList {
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

include!("webidl.rs");

impl Event {
    pub fn from_host(raw: u32) -> Event {
        Event { raw }
    }
}
