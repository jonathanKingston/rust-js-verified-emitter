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

#[unsafe(no_mangle)]
pub fn read_host(raw: u32, label: &str, argument: u32) -> u32 {
    assert_eq!(label, "leaf-text");
    assert!(argument >= raw);
    argument
}

fn main() {
    let delta: u32 = std::env::args().nth(2).unwrap().parse().unwrap();
    std::panic::set_hook(Box::new(|_| {}));
    let root = std::env::args().nth(3);
    match std::panic::catch_unwind(|| match root.as_deref() {
        Some("observe_snapshot") => {
            let state = fixture::observe_snapshot(delta);
            format!(
                r#"{{"cell":{{"value":{}}},"stable":{}}}"#,
                state.cell.value, state.stable
            )
        }
        Some("observe_owned") => fixture::observe_owned(delta).to_string(),
        Some("observe_release") => fixture::observe_release(delta).to_string(),
        Some("observe_readonly") => fixture::observe_readonly(delta).to_string(),
        Some("observe_readonly_conditional") => {
            fixture::observe_readonly_conditional(delta).to_string()
        }
        Some("observe_optional_editing") => fixture::observe_optional_editing(delta).to_string(),
        Some("observe_empty_editing") => fixture::observe_empty_editing(delta).to_string(),
        Some("observe_readonly_host") => fixture::observe_readonly_host(delta).to_string(),
        Some("observe_static_host") => fixture::observe_static_host(delta).to_string(),
        Some("observe_text_helper") => fixture::observe_text_helper(delta).to_string(),
        Some("observe_vec_append") => fixture::observe_vec_append(delta).to_string(),
        Some("observe_snapshot_vec") => {
            let state = fixture::observe_snapshot_vec(delta);
            format!(
                r#"{{"value":{{"value":{}}},"bytes":{:?}}}"#,
                state.value.value, state.bytes
            )
        }

        _ => fixture::observe_and_update(delta).to_string(),
    }) {
        Ok(result) => println!("{result}"),
        Err(error) if error.downcast_ref::<&str>() == Some(&"attempt to add with overflow") => {
            println!("overflow");
        }
        Err(error) => std::panic::resume_unwind(error),
    }
}
