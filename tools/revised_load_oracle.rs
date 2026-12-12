//! Native oracle for the unchanged storage codec and restore path.
//! Length-prefixed UTF-8 includes malformed JSON containing control bytes.
#![allow(dead_code)]
#[path = "../browser-rust/todomvc/src/json.rs"]
mod json;
#[path = "../src/todo.rs"]
mod todo;

fn main() {
    use std::io::Read;
    let codec = match std::env::args().nth(1).as_deref() {
        None => false,
        Some("--codec") => true,
        _ => panic!("unexpected oracle mode"),
    };
    let mut data = Vec::new();
    std::io::stdin().read_to_end(&mut data).unwrap();
    let mut remaining = data.as_slice();
    while !remaining.is_empty() {
        let (length, rest) = remaining.split_at(4);
        let (text, rest) = rest.split_at(u32::from_le_bytes(length.try_into().unwrap()) as usize);
        let saved = json::decode(std::str::from_utf8(text).unwrap());
        if codec {
            match saved {
                Some(value) => println!("{}", json::encode(&value)),
                None => println!("null"),
            }
            remaining = rest;
            continue;
        }
        let model = match saved {
            Some(snapshot) => todo::restore(&snapshot),
            None => todo::new_model(),
        };
        assert!(matches!(model.filter, todo::Filter::All));
        println!("{}", json::encode(&todo::snapshot(&model)));
        remaining = rest;
    }
}
