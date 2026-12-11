unsafe extern "Rust" {
    safe fn get_owned_text() -> String;
    safe fn equal_text(left: &str, right: &str) -> bool;
    safe fn other_text_callback(left: &str, right: &str) -> bool;
}

fn read_owned() -> String {
    get_owned_text()
}

fn same_text(left: &str, right: &str) -> bool {
    equal_text(left, right)
}

// Retain a globally authorized host of the same type for the scope control.
pub fn other_text(left: &str, right: &str) -> bool {
    other_text_callback(left, right)
}

pub fn select_route() -> u32 {
    let text = read_owned();
    let view = text.as_str();
    if same_text(view, "#/active") {
        1
    } else if same_text(view, "#/completed") {
        2
    } else {
        0
    }
}

#[cfg(native_oracle)]
mod native {
    use std::{cell::RefCell, panic};

    thread_local! {
        static STATE: RefCell<(String, String, Vec<String>)> = RefCell::default();
    }

    #[unsafe(export_name = "get_owned_text")]
    pub fn get() -> String {
        STATE.with_borrow_mut(|(text, fail_at, trace)| {
            trace.push("read".into());
            if fail_at == "read" {
                panic::panic_any("original failure");
            }
            text.clone()
        })
    }

    #[unsafe(export_name = "equal_text")]
    pub fn compare(left: &str, right: &str) -> bool {
        STATE.with_borrow_mut(|(text, fail_at, trace)| {
            assert_eq!(left, text);
            trace.push(right.into());
            if fail_at == right {
                panic::panic_any("original failure");
            }
            left == right
        })
    }

    #[unsafe(export_name = "other_text_callback")]
    pub fn unused(_: &str, _: &str) -> bool {
        panic!("unapproved callback")
    }

    pub fn run() {
        let args: Vec<_> = std::env::args().skip(1).collect();
        let [text, fail_at] = args.as_slice() else {
            panic!("expected TEXT FAIL_AT");
        };
        STATE.with_borrow_mut(|state| *state = (text.clone(), fail_at.clone(), Vec::new()));
        panic::set_hook(Box::new(|_| {}));
        match panic::catch_unwind(super::select_route) {
            Ok(code) => println!("{code}"),
            Err(error) => {
                assert_eq!(error.downcast_ref::<&str>(), Some(&"original failure"));
                println!("failure");
            }
        }
        STATE.with_borrow(|(_, _, trace)| println!("{}", trace.join(",")));
    }
}

#[cfg(native_oracle)]
fn main() {
    native::run();
}
