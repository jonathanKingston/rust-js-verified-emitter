#![allow(dead_code)]

#[cfg(not(native_oracle))]
unsafe extern "Rust" {
    safe fn dom_closest(raw: u32, selector: &str) -> u32;
    safe fn dom_get_id(raw: u32) -> u32;
}

struct Element {
    raw: u32,
}
struct Event {
    raw: u32,
}
fn optional_element(raw: u32) -> Option<Element> {
    if raw == 0 {
        None
    } else {
        Some(Element { raw })
    }
}
impl Element {
    fn id(&self) -> u32 {
        dom_get_id(self.raw)
    }
}
impl Event {
    fn closest(&self, selector: &str) -> Option<Element> {
        optional_element(dom_closest(self.raw, selector))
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

fn matches(event: &Event, selector: &str) -> bool {
    match event.closest(selector) {
        Some(_) => true,
        None => false,
    }
}

pub fn find_target(raw: u32) -> Option<u32> {
    target_id(&Event { raw })
}
pub fn find_match(raw: u32) -> bool {
    matches(&Event { raw }, ".e\u{301}\0🦀")
}

#[cfg(native_oracle)]
std::thread_local! {
    static TRACE: std::cell::RefCell<Vec<(&'static str, u32, String)>> =
        const { std::cell::RefCell::new(Vec::new()) };
    static OUTCOME: std::cell::Cell<(u32,u32,Option<&'static str>)> =
        const { std::cell::Cell::new((0,0,None)) };
}
#[cfg(native_oracle)]
#[derive(Debug, PartialEq, Eq)]
struct OriginalFailure;
#[cfg(native_oracle)]
fn dom_closest(raw: u32, selector: &str) -> u32 {
    TRACE.with(|trace| {
        trace
            .borrow_mut()
            .push(("dom_closest", raw, selector.to_owned()))
    });
    let (node, _, fail) = OUTCOME.get();
    if fail == Some("dom_closest") {
        std::panic::panic_any(OriginalFailure);
    }
    node
}
#[cfg(native_oracle)]
fn dom_get_id(raw: u32) -> u32 {
    TRACE.with(|trace| trace.borrow_mut().push(("dom_get_id", raw, String::new())));
    let (_, id, fail) = OUTCOME.get();
    if fail == Some("dom_get_id") {
        std::panic::panic_any(OriginalFailure);
    }
    id
}

#[cfg(native_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for (raw, node, id, fail) in [
        (0, 0, 17, None),
        (1, 5, 0, None),
        (u32::MAX, 77, u32::MAX, None),
        (7, u32::MAX, 1, None),
        (3, 0, 0, Some("dom_closest")),
        (9, 4, 0, Some("dom_get_id")),
    ] {
        OUTCOME.set((node, id, fail));
        for (matches, selector) in [(false, "li[data-id]"), (true, ".e\u{301}\0🦀")] {
            TRACE.with(|trace| trace.borrow_mut().clear());
            let result = std::panic::catch_unwind(|| {
                if matches {
                    (None, find_match(raw))
                } else {
                    (find_target(raw), false)
                }
            });
            let is_error =
                fail == Some("dom_closest") || !matches && node != 0 && fail == Some("dom_get_id");
            if is_error {
                assert_eq!(
                    *result.unwrap_err().downcast::<OriginalFailure>().unwrap(),
                    OriginalFailure
                );
            } else if matches {
                assert_eq!(result.unwrap(), (None, node != 0));
            } else {
                assert_eq!(
                    result.unwrap(),
                    ((node != 0 && id != 0).then_some(id), false)
                );
            }
            let mut want = vec![("dom_closest", raw, selector.to_owned())];
            if !matches && node != 0 && fail != Some("dom_closest") {
                want.push(("dom_get_id", node, String::new()));
            }
            assert_eq!(TRACE.with(|trace| trace.borrow().clone()), want);
        }
    }
    println!("native closest, presence, and target ID passed twelve ordered histories");
}
