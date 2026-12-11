// Compile the unchanged browser app and expose only the private query helpers.
include!(env!("TODO_EVENT_APP"));

fn query(which: &str, handle: u32, selector: &str) -> String {
    let event = Event::from_host(handle);
    match which {
        "matches" => matches(&event, selector).to_string(),
        "target" => target_id(&event).map_or("null".into(), |id| id.to_string()),
        _ => unreachable!(),
    }
}

use std::cell::RefCell;
use std::panic::{catch_unwind, panic_any};

#[derive(Debug, PartialEq)]
enum Fault {
    Closest,
    Id,
}

thread_local! {
    static OBSERVATION: RefCell<(String, Vec<String>)> = RefCell::default();
}

#[unsafe(no_mangle)]
fn dom_closest(handle: u32, selector: &str) -> u32 {
    assert_eq!(handle, u32::MAX);
    OBSERVATION.with_borrow_mut(|(mode, trace)| {
        trace.push(selector.into());
        match mode.as_str() {
            "miss" => 0,
            "closest-error" => panic_any(Fault::Closest),
            _ => u32::MAX,
        }
    })
}

#[unsafe(no_mangle)]
fn dom_get_id(handle: u32) -> u32 {
    assert_eq!(handle, u32::MAX);
    OBSERVATION.with_borrow_mut(|(mode, trace)| {
        trace.push("id".into());
        match mode.as_str() {
            "zero" => 0,
            "id-error" => panic_any(Fault::Id),
            _ => u32::MAX,
        }
    })
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for (helper, modes) in [
        ("matches", &["miss", "max", "closest-error"][..]),
        (
            "target",
            &["miss", "zero", "max", "closest-error", "id-error"][..],
        ),
    ] {
        for &mode in modes {
            OBSERVATION.set((mode.into(), vec![]));
            let result = catch_unwind(|| query(helper, u32::MAX, ".λ🦀"));
            let value = match result {
                Ok(value) => value,
                Err(payload) => match payload
                    .downcast_ref::<Fault>()
                    .expect("original host panic")
                {
                    Fault::Closest => "closest-error".into(),
                    Fault::Id => "id-error".into(),
                },
            };
            let (_, trace) = OBSERVATION.take();
            println!("{helper}\t{mode}\t{value}\t{}", trace.join(","));
        }
    }
}
