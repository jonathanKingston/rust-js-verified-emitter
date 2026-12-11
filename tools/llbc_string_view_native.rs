#[path = "llbc_string_view_fixture.rs"]
mod fixture;

use std::io::Read;

#[unsafe(no_mangle)]
pub fn open_saved(key: &str) -> Option<fixture::Saved> {
    assert_eq!(key, "text-view");
    match std::env::args().nth(1).as_deref() {
        Some("absent") => None,
        Some("present") => {
            let mut title = String::new();
            std::io::stdin().read_to_string(&mut title).unwrap();
            Some(fixture::Saved { title })
        }
        _ => panic!("expected present or absent"),
    }
}

fn main() {
    print!("{}", fixture::restore_title());
}
