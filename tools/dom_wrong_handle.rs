#[path = "../browser-rust/js-dom/src/lib.rs"]
mod dom;

pub fn use_event_as_element(event: &dom::Event) {
    event.set_text_content("wrong handle");
}
