#[path = "llbc_readonly_value_branch_fixture.rs"]
mod fixture;

use std::{cell::RefCell, panic};

thread_local! {
    static HOST: RefCell<(Option<u32>, Vec<String>)> = RefCell::default();
}

#[unsafe(no_mangle)]
fn open_saved(key: &str) -> Option<fixture::Saved> {
    assert_eq!(key, "wire-and-storage");
    HOST.with_borrow_mut(|(value, trace)| {
        trace.push("open".to_owned());
        value.map(|value| fixture::Saved { value })
    })
}

#[unsafe(no_mangle)]
fn text_word(text: &str) -> u32 {
    HOST.with_borrow_mut(|(_, trace)| trace.push(format!("suffix={text:?}")));
    text.len().try_into().unwrap()
}

fn main() {
    panic::set_hook(Box::new(|_| {}));
    let [value, mode]: [String; 2] = std::env::args()
        .skip(1)
        .collect::<Vec<_>>()
        .try_into()
        .unwrap();
    HOST.with_borrow_mut(|(input, _)| {
        *input = (value != "none").then(|| value.parse().unwrap());
    });
    match panic::catch_unwind(|| fixture::observe(mode.parse().unwrap())) {
        Ok(value) => println!("{value}"),
        Err(failure) => {
            assert_eq!(
                failure.downcast_ref::<&str>().copied(),
                Some("attempt to add with overflow")
            );
            println!("overflow");
        }
    }
    HOST.with_borrow_mut(|(_, trace)| println!("{}", trace.join(",")));
}
