//! Test adapter for the unchanged TodoMVC model and extracted string fixture.
#[allow(dead_code)]
#[path = "fixtures/aeneas-borrowed-text.rs"]
mod text;
#[allow(dead_code)]
#[path = "../src/todo.rs"]
mod todo;

fn text_rows() {
    use std::io::BufRead;
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let bytes = (0..line.len())
            .step_by(2)
            .map(|offset| u8::from_str_radix(&line[offset..offset + 2], 16).unwrap())
            .collect::<Vec<_>>();
        let input = std::str::from_utf8(&bytes).unwrap();
        let hex =
            |text: String| -> String { text.bytes().map(|byte| format!("{byte:02x}")).collect() };
        println!(
            "{}|{}|{}|{}|{}",
            text::ignore_str(input),
            text::is_empty(input),
            hex(text::copy_text(input)),
            hex(text::trimmed(input)),
            text::trimmed_empty(input)
        );
    }
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("--text-rows") {
        text_rows();
        return;
    }
    let cases = [
        ("", None),
        (" \t\n\r\u{b}\u{c}\u{85}\u{a0}\u{3000}", None),
        (" \u{85}é😀\u{a0} ", Some("é😀")),
        (" \u{feff} ", Some("\u{feff}")),
        ("\u{85}\u{feff}\u{85}", Some("\u{feff}")),
        ("\u{2003}e\u{301}\0😀\u{2029}", Some("e\u{301}\0😀")),
        (" \u{200b}x\u{180e} ", Some("\u{200b}x\u{180e}")),
    ];
    for (input, expected) in cases {
        let mut model = todo::new_model();
        assert_eq!(todo::add(&mut model, input), expected.is_some());
        match expected {
            Some(title) => {
                assert_eq!(model.tasks.len(), 1);
                assert_eq!(model.tasks[0].title, title);
                assert_eq!(model.tasks[0].id, 1);
                assert!(!model.tasks[0].done);
                assert_eq!(model.next_id, 2);
            }
            None => {
                assert!(model.tasks.is_empty());
                assert_eq!(model.next_id, 1);
            }
        }
        assert_eq!(model.filter as u32, 0);
    }

    let mut model = todo::new_model();
    assert!(todo::add(&mut model, "existing"));
    model.next_id = u32::MAX;
    assert!(!todo::add(&mut model, "new"));
    assert_eq!(model.next_id, u32::MAX);
    assert_eq!(model.tasks.len(), 1);
    assert_eq!(model.tasks[0].title, "existing");
    assert_eq!(model.filter as u32, 0);

    println!("{}", text::control(false));
    println!("{}", text::control(true));
    println!("{}", text::make_owned());
    println!("{} native Todo add cases passed", cases.len() + 1);
}
