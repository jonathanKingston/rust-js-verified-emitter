#[cfg(not(native_oracle))]
unsafe extern "Rust" {
    safe fn dom_attribute(raw: u32, name: &str, value: &str);
    safe fn dom_set_checked(raw: u32, state: bool);
    safe fn dom_text(raw: u32, text: &str);
    safe fn dom_set_value(raw: u32, text: &str);
    safe fn dom_focus(raw: u32);
}

pub struct Element {
    pub raw: u32,
}
pub struct Task {
    pub id: u32,
    pub done: bool,
    pub title: String,
}

impl Element {
    pub fn set_attribute(&self, name: &str, value: &str) {
        dom_attribute(self.raw, name, value);
    }
    pub fn set_checked(&self, state: bool) {
        dom_set_checked(self.raw, state);
    }
    pub fn set_text(&self, text: &str) {
        dom_text(self.raw, text);
    }
    pub fn set_value(&self, text: &str) {
        dom_set_value(self.raw, text);
    }
    pub fn focus(&self) {
        dom_focus(self.raw);
    }
}

fn child(parent: &Element, selector: &str) -> Element {
    #[cfg(native_oracle)]
    record("child", &[&parent.raw.to_string(), selector]);
    let _ = selector;
    Element { raw: parent.raw }
}

pub fn update_row(item: &Element, task: &Task, editing: bool) {
    let class = if editing {
        if task.done {
            "completed editing"
        } else {
            "editing"
        }
    } else if task.done {
        "completed"
    } else {
        ""
    };
    item.set_attribute("class", class);
    let title = task.title.as_str();
    let toggle = child(item, ".toggle");
    toggle.set_checked(task.done);
    toggle.set_attribute("aria-label", title);
    child(item, "label").set_text(title);
    if editing {
        let input = child(item, ".edit");
        input.set_value(title);
        input.focus();
    }
}

#[cfg(native_oracle)]
thread_local! {
    static TRACE: std::cell::RefCell<Vec<(String, Vec<String>)>> = const { std::cell::RefCell::new(Vec::new()) };
    static STOP: std::cell::Cell<usize> = const { std::cell::Cell::new(usize::MAX) };
}

#[cfg(native_oracle)]
#[derive(Debug, PartialEq, Eq)]
struct Original;

#[cfg(native_oracle)]
fn record(name: &str, args: &[&str]) {
    let index = TRACE.with(|trace| {
        let mut trace = trace.borrow_mut();
        trace.push((name.into(), args.iter().map(|s| String::from(*s)).collect()));
        trace.len() - 1
    });
    if STOP.get() == index {
        std::panic::panic_any(Original);
    }
}

#[cfg(native_oracle)]
fn dom_attribute(raw: u32, name: &str, value: &str) {
    record("dom_attribute", &[&raw.to_string(), name, value]);
}
#[cfg(native_oracle)]
fn dom_set_checked(raw: u32, state: bool) {
    record("dom_set_checked", &[&raw.to_string(), &state.to_string()]);
}
#[cfg(native_oracle)]
fn dom_text(raw: u32, text: &str) {
    record("dom_text", &[&raw.to_string(), text]);
}
#[cfg(native_oracle)]
fn dom_set_value(raw: u32, text: &str) {
    record("dom_set_value", &[&raw.to_string(), text]);
}
#[cfg(native_oracle)]
fn dom_focus(raw: u32) {
    record("dom_focus", &[&raw.to_string()]);
}

#[cfg(native_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for title in ["", "\0 e\u{301} 🚀 \n"] {
        for done in [false, true] {
            for editing in [false, true] {
                let item = Element { raw: 17 };
                let task = Task {
                    id: 17,
                    done,
                    title: title.to_owned(),
                };
                let class = match (editing, done) {
                    (true, true) => "completed editing",
                    (true, false) => "editing",
                    (false, true) => "completed",
                    _ => "",
                };
                let mut want = vec![
                    ("dom_attribute", vec!["17", "class", class]),
                    ("child", vec!["17", ".toggle"]),
                    (
                        "dom_set_checked",
                        vec!["17", if done { "true" } else { "false" }],
                    ),
                    ("dom_attribute", vec!["17", "aria-label", title]),
                    ("child", vec!["17", "label"]),
                    ("dom_text", vec!["17", title]),
                ];
                if editing {
                    want.extend([
                        ("child", vec!["17", ".edit"]),
                        ("dom_set_value", vec!["17", title]),
                        ("dom_focus", vec!["17"]),
                    ]);
                }
                for stop in 0..=want.len() {
                    TRACE.with(|trace| trace.borrow_mut().clear());
                    STOP.set(stop);
                    let result = std::panic::catch_unwind(|| update_row(&item, &task, editing));
                    if stop == want.len() {
                        assert!(result.is_ok());
                    } else {
                        assert_eq!(
                            result.unwrap_err().downcast::<Original>().unwrap().as_ref(),
                            &Original
                        );
                    }
                    let actual = TRACE.with(|trace| trace.borrow().clone());
                    assert_eq!(
                        actual
                            .iter()
                            .map(|(name, args)| (
                                name.as_str(),
                                args.iter().map(String::as_str).collect::<Vec<_>>()
                            ))
                            .collect::<Vec<_>>(),
                        want[..(stop + 1).min(want.len())]
                    );
                }
            }
        }
    }
    println!("readonly title source passed all 8 success cases and 60 injected failure positions");
}
