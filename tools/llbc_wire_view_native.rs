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
    println!("{}", fixture::read_version());
}
