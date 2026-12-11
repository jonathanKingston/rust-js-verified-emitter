#[allow(dead_code)] // Preserve the fixture-only element drop in Charon, not this runner.
#[path = "llbc_wire_drop_fixture.rs"]
mod fixture;

#[unsafe(no_mangle)]
pub fn open_snapshot(key: &str) -> Option<fixture::Saved> {
    assert_eq!(key, "wire-demo");
    let (version, items) = match std::env::args().nth(1).as_deref() {
        Some("none") => return None,
        Some("empty") => (12, vec![]),
        Some("populated") => (
            9,
            vec![fixture::Entry {
                complete: true,
                title: "task".into(),
            }],
        ),
        Some("overflow") => (
            u32::MAX,
            vec![fixture::Entry {
                complete: false,
                title: "task".into(),
            }],
        ),
        _ => panic!("unknown native wire drop case"),
    };
    Some(fixture::Saved { version, items })
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    match std::panic::catch_unwind(fixture::read_saved) {
        Ok(value) => println!("{value}"),
        Err(error) if error.downcast_ref::<&str>() == Some(&"attempt to add with overflow") => {
            println!("overflow");
        }
        Err(error) => std::panic::resume_unwind(error),
    }
}
