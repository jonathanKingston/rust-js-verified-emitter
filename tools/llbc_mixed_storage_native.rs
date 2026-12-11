#[path = "llbc_mixed_storage_fixture.rs"]
mod fixture;

#[unsafe(no_mangle)]
pub fn open_saved(key: &str) -> Option<fixture::Saved> {
    assert_eq!(key, "wire-and-storage");
    let Some(raw) = std::env::args().nth(1) else {
        panic!("missing fixture");
    };
    (raw != "none").then(|| fixture::Saved {
        value: raw.parse().unwrap(),
    })
}

#[unsafe(no_mangle)]
pub fn text_word(text: &str) -> u32 {
    assert_eq!(text, "suffix-text");
    0
}

fn main() {
    let delta: u32 = std::env::args().nth(2).unwrap().parse().unwrap();
    std::panic::set_hook(Box::new(|_| {}));
    let run = match std::env::args().nth(3).as_deref() {
        Some("observe_owned") => fixture::observe_owned,
        Some("observe_release") => fixture::observe_release,
        Some("observe_text_helper") => fixture::observe_text_helper,
        Some("observe_vec_append") => fixture::observe_vec_append,
        _ => fixture::observe_and_update,
    };
    match std::panic::catch_unwind(|| run(delta)) {
        Ok(result) => println!("{result}"),
        Err(error) if error.downcast_ref::<&str>() == Some(&"attempt to add with overflow") => {
            println!("overflow");
        }
        Err(error) => std::panic::resume_unwind(error),
    }
}
