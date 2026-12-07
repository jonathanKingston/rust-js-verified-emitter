//! Small DOM surface for the Charon LLBC JavaScript backend.

/// A node handle valid within the current browser callback.
pub struct Element {
    raw: u32,
}

/// A browser event scoped to its listener callback.
pub struct Event {
    raw: u32,
}

/// A registered listener. Call `remove` to detach it.
pub struct Listener {
    raw: u32,
}

unsafe extern "Rust" {
    safe fn dom_query(root: u32, selector: &str) -> u32;
    safe fn dom_create(tag: &str) -> u32;
    safe fn dom_closest(event: u32, selector: &str) -> u32;
    safe fn dom_html(node: u32, html: &str);
    safe fn dom_text(node: u32, text: &str);
    safe fn dom_number_text(node: u32, number: u32);
    safe fn dom_append(parent: u32, child: u32);
    safe fn dom_insert_before(parent: u32, child: u32, next: u32);
    safe fn dom_first_child(node: u32) -> u32;
    safe fn dom_next_sibling(node: u32) -> u32;
    safe fn dom_remove(node: u32);
    safe fn dom_attribute(node: u32, name: &str, value: &str);
    safe fn dom_id(node: u32, id: u32);
    safe fn dom_get_id(node: u32) -> u32;
    safe fn dom_hidden(node: u32, value: bool);
    safe fn dom_checked(node: u32) -> bool;
    safe fn dom_set_checked(node: u32, value: bool);
    safe fn dom_value(node: u32) -> String;
    safe fn dom_set_value(node: u32, value: &str);
    safe fn dom_focus(node: u32);
    safe fn dom_key(event: u32) -> String;
    safe fn dom_prevent_default(event: u32);
    safe fn dom_hash() -> String;
    safe fn dom_text_eq(left: &str, right: &str) -> bool;
    safe fn dom_listen(node: u32, kind: &str, action: u32) -> u32;
    safe fn dom_unlisten(listener: u32);
}

fn optional_element(raw: u32) -> Option<Element> {
    if raw == 0 {
        None
    } else {
        Some(Element { raw })
    }
}

pub fn query(selector: &str) -> Option<Element> {
    optional_element(dom_query(0, selector))
}

pub fn create(tag: &str) -> Element {
    Element {
        raw: dom_create(tag),
    }
}

pub fn hash() -> String {
    dom_hash()
}

pub fn text_eq(left: &str, right: &str) -> bool {
    dom_text_eq(left, right)
}

pub fn listen_window(kind: &str, action: u32) -> Listener {
    Listener {
        raw: dom_listen(0, kind, action),
    }
}

impl Element {
    pub fn query_in(&self, selector: &str) -> Option<Element> {
        optional_element(dom_query(self.raw, selector))
    }

    pub fn set_markup(&self, html: &'static str) {
        dom_html(self.raw, html);
    }

    pub fn set_text(&self, text: &str) {
        dom_text(self.raw, text);
    }

    pub fn set_number_text(&self, number: u32) {
        dom_number_text(self.raw, number);
    }

    pub fn append(&self, child: &Element) {
        dom_append(self.raw, child.raw);
    }

    pub fn insert_before(&self, child: &Element, next: &Element) {
        dom_insert_before(self.raw, child.raw, next.raw);
    }

    pub fn first_element_child(&self) -> Option<Element> {
        optional_element(dom_first_child(self.raw))
    }

    pub fn next_element_sibling(&self) -> Option<Element> {
        optional_element(dom_next_sibling(self.raw))
    }

    pub fn remove_node(&self) {
        dom_remove(self.raw);
    }

    pub fn set_attribute(&self, name: &str, value: &str) {
        dom_attribute(self.raw, name, value);
    }

    pub fn set_id(&self, id: u32) {
        dom_id(self.raw, id);
    }

    pub fn id(&self) -> u32 {
        dom_get_id(self.raw)
    }

    pub fn set_hidden(&self, value: bool) {
        dom_hidden(self.raw, value);
    }

    pub fn checked(&self) -> bool {
        dom_checked(self.raw)
    }

    pub fn set_checked(&self, value: bool) {
        dom_set_checked(self.raw, value);
    }

    pub fn value(&self) -> String {
        dom_value(self.raw)
    }

    pub fn set_value(&self, value: &str) {
        dom_set_value(self.raw, value);
    }

    pub fn focus(&self) {
        dom_focus(self.raw);
    }

    pub fn listen(&self, kind: &str, action: u32) -> Listener {
        Listener {
            raw: dom_listen(self.raw, kind, action),
        }
    }
}

impl Event {
    pub fn from_host(raw: u32) -> Event {
        Event { raw }
    }

    pub fn closest(&self, selector: &str) -> Option<Element> {
        optional_element(dom_closest(self.raw, selector))
    }

    pub fn key(&self) -> String {
        dom_key(self.raw)
    }

    pub fn prevent_default(&self) {
        dom_prevent_default(self.raw);
    }
}

impl Listener {
    pub fn remove(self) {
        dom_unlisten(self.raw);
    }
}
