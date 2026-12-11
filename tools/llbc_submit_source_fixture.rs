#![allow(dead_code)]

#[cfg(not(native_oracle))]
unsafe extern "Rust" {
    safe fn prevent_action(raw: u32);
    safe fn find_field(selector: &str) -> u32;
    safe fn read_value(raw: u32) -> String;
    safe fn write_value(raw: u32, text: &str);
    safe fn commit_state(next_id: u32, save: bool);
}

struct Entry {
    id: u32,
    done: bool,
    title: String,
}
struct List {
    rows: Vec<Entry>,
    next_id: u32,
}
pub struct Form {
    model: List,
}
pub struct Submission {
    raw: u32,
}
struct Textbox {
    raw: u32,
}

impl Submission {
    fn prevent(&self) {
        prevent_action(self.raw);
    }
}
impl Textbox {
    fn value(&self) -> String {
        read_value(self.raw)
    }

    fn clear_to(&self, text: &str) {
        write_value(self.raw, text);
    }
}

fn lookup(selector: &str) -> Textbox {
    Textbox {
        raw: find_field(selector),
    }
}

fn append_entry(model: &mut List, input: &str) -> bool {
    let title = input.trim();
    if title.is_empty() || model.next_id == 4_294_967_295 {
        return false;
    }
    let id = model.next_id;
    model.rows.push(Entry {
        id,
        done: false,
        title: String::from(title),
    });
    model.next_id += 1;
    true
}

fn apply(form: &Form, save: bool) {
    commit_state(form.model.next_id, save);
}

pub fn submit(form: &mut Form, event: &Submission) {
    event.prevent();
    let field = lookup(".entry");
    let title = field.value();
    let changed = append_entry(&mut form.model, title.as_str());
    if changed {
        field.clear_to("");
        apply(form, true);
    }
}

#[cfg(native_oracle)]
std::thread_local! {
    static CALLS: std::cell::RefCell<Vec<&'static str>> = const { std::cell::RefCell::new(Vec::new()) };
    static STOP: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
    static TITLE: std::cell::Cell<&'static str> = const { std::cell::Cell::new("") };
}
#[cfg(native_oracle)]
#[derive(Debug, Eq, PartialEq)]
struct OriginalFailure;

#[cfg(native_oracle)]
fn call(name: &'static str) {
    CALLS.with(|trace| trace.borrow_mut().push(name));
    if STOP.get() == Some(name) {
        std::panic::panic_any(OriginalFailure);
    }
}

#[cfg(native_oracle)]
fn prevent_action(raw: u32) {
    assert_eq!(raw, 17);
    call("prevent");
}
#[cfg(native_oracle)]
fn find_field(selector: &str) -> u32 {
    assert_eq!(selector, ".entry");
    call("find");
    43
}
#[cfg(native_oracle)]
fn read_value(raw: u32) -> String {
    assert_eq!(raw, 43);
    call("value");
    TITLE.get().into()
}
#[cfg(native_oracle)]
fn write_value(raw: u32, text: &str) {
    assert_eq!((raw, text), (43, ""));
    call("clear");
}
#[cfg(native_oracle)]
fn commit_state(next_id: u32, save: bool) {
    assert_eq!((next_id, save), (2, true));
    call("apply");
}

#[cfg(native_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let nominal = ["prevent", "find", "value", "clear", "apply"];
    for (title, next_id, changes) in [
        (" \u{85} ", 1, false),
        (" \0 🦀 ", 1, true),
        ("hello", u32::MAX, false),
    ] {
        for fail in [
            None,
            Some("prevent"),
            Some("find"),
            Some("value"),
            Some("clear"),
            Some("apply"),
        ] {
            let mut state = Form {
                model: List {
                    rows: vec![],
                    next_id,
                },
            };
            TITLE.set(title);
            CALLS.with(|trace| trace.borrow_mut().clear());
            STOP.set(fail);
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                submit(&mut state, &Submission { raw: 17 })
            }));
            let expected = &nominal[..if changes { 5 } else { 3 }];
            let failure = fail.and_then(|failed| expected.iter().position(|name| *name == failed));
            let length = failure.map_or(expected.len(), |index| index + 1);
            if failure.is_some() {
                assert_eq!(
                    *result.unwrap_err().downcast::<OriginalFailure>().unwrap(),
                    OriginalFailure
                );
            } else {
                assert!(result.is_ok());
            }
            assert_eq!(
                CALLS.with(|trace| trace.borrow().clone()),
                expected[..length]
            );
            let mutated = changes && length >= 4;
            assert_eq!(state.model.rows.len(), usize::from(mutated));
            assert_eq!(state.model.next_id, if mutated { 2 } else { next_id });
            if mutated {
                let row = &state.model.rows[0];
                assert_eq!((row.id, row.done, row.title.as_str()), (1, false, "\0 🦀"));
            }
        }
    }
    println!("native submit passed 18 success, short-circuit and failure histories");
}
