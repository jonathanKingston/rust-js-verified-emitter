#![allow(dead_code)]

#[cfg(not(native_oracle))]
unsafe extern "Rust" {
    safe fn dom_value(raw: u32) -> String;
    safe fn dom_key(raw: u32) -> String;
    safe fn dom_checked(raw: u32) -> bool;
}

struct Element {
    raw: u32,
}
struct Event {
    raw: u32,
}

impl Element {
    fn value(&self) -> String {
        dom_value(self.raw)
    }
    fn unwitnessed(&self) -> String {
        if dom_checked(self.raw) {
            dom_value(self.raw)
        } else {
            dom_key(self.raw)
        }
    }

    fn checked(&self) -> bool {
        dom_checked(self.raw)
    }
}
impl Event {
    fn key(&self) -> String {
        dom_key(self.raw)
    }
}

pub fn read_value(raw: u32) -> String {
    let element = Element { raw };
    element.value()
}
pub fn read_key(raw: u32) -> String {
    let event = Event { raw };
    event.key()
}
pub fn read_checked(raw: u32) -> bool {
    let element = Element { raw };
    element.checked()
}

pub fn read_unwitnessed(raw: u32) -> String {
    let element = Element { raw };
    element.unwitnessed()
}

#[cfg(native_oracle)]
thread_local! {
    static TRACE: std::cell::RefCell<Vec<(&'static str, u32)>> = const { std::cell::RefCell::new(vec![]) };
    static FAIL: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
}
#[cfg(native_oracle)]
#[derive(Debug, PartialEq, Eq)]
struct OriginalFailure;
#[cfg(native_oracle)]
fn observe(name: &'static str, raw: u32) {
    TRACE.with(|trace| trace.borrow_mut().push((name, raw)));
    if FAIL.get() == Some(name) {
        std::panic::panic_any(OriginalFailure);
    }
}
#[cfg(native_oracle)]
fn dom_value(raw: u32) -> String {
    observe("dom_value", raw);
    if raw == 0 {
        String::new()
    } else {
        "\0 e\u{301} 🚀 \n".to_owned()
    }
}
#[cfg(native_oracle)]
fn dom_key(raw: u32) -> String {
    observe("dom_key", raw);
    if raw == 0 {
        String::new()
    } else {
        "Enter🦀".to_owned()
    }
}
#[cfg(native_oracle)]
fn dom_checked(raw: u32) -> bool {
    observe("dom_checked", raw);
    raw != 0
}

#[cfg(native_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let sequence = ["dom_value", "dom_key", "dom_checked"];
    for raw in [0, u32::MAX] {
        for fail in [
            None,
            Some(sequence[0]),
            Some(sequence[1]),
            Some(sequence[2]),
        ] {
            TRACE.with(|trace| trace.borrow_mut().clear());
            FAIL.set(fail);
            let result =
                std::panic::catch_unwind(|| (read_value(raw), read_key(raw), read_checked(raw)));
            let length = if let Some(fail) = fail {
                let error = result.unwrap_err().downcast::<OriginalFailure>().unwrap();
                assert_eq!(*error, OriginalFailure);
                sequence.iter().position(|entry| *entry == fail).unwrap() + 1
            } else {
                let (value, key, checked) = result.unwrap();
                assert_eq!(
                    (value.as_str(), key.as_str(), checked),
                    if raw == 0 {
                        ("", "", false)
                    } else {
                        ("\0 e\u{301} 🚀 \n", "Enter🦀", true)
                    }
                );
                sequence.len()
            };
            assert_eq!(
                TRACE.with(|trace| trace.borrow().clone()),
                sequence[..length]
                    .iter()
                    .map(|&entry| (entry, raw))
                    .collect::<Vec<_>>()
            );
        }
    }
    println!("native DOM getter oracle passed eight ordered histories");
}
