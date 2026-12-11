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
    match std::env::args().nth(2).as_deref().unwrap_or("restore_title") {
        "restore_title" => print!("{}", fixture::restore_title()),
        "trim_saved_title" => print!("{}", fixture::trim_saved_title()),
        "saved_title_is_blank" => print!("{}", fixture::saved_title_is_blank()),
        "select_saved_title" => print!("{}", fixture::select_saved_title()),
        _ => panic!("unknown text fixture"),
    }
}
