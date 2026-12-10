#[path = "llbc_wire_view_fixture.rs"]
mod fixture;

#[unsafe(no_mangle)]
pub fn open_saved(key: &str) -> Option<fixture::Saved> {
    assert_eq!(key, "wire-demo");
    match std::env::args().nth(1).as_deref() {
        Some("none") => None,
        Some("enabled") => Some(fixture::Saved {
            version: u32::MAX,
            enabled: true,
        }),
        Some("disabled") => Some(fixture::Saved {
            version: 12,
            enabled: false,
        }),
        _ => panic!("unknown native wire fixture case"),
    }
}

fn main() {
    let value = match std::env::args().nth(2).as_deref() {
        Some("inline") => fixture::read_version(),
        Some("call") => fixture::read_version_called(),
        _ => panic!("unknown native wire fixture route"),
    };
    println!("{value}");
}
