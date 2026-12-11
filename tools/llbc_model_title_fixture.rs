struct Row {
    label: String,
    identity: u32,
}
pub struct List {
    seed: bool,
    items: Vec<Row>,
}

fn remove(list: &mut List, id: u32) -> bool {
    if let Some(position) = list.items.iter().position(|row| row.identity == id) {
        list.items.remove(position);
        true
    } else {
        false
    }
}

pub fn revise(list: &mut List, id: u32, input: &str) -> bool {
    let label = input.trim();
    if label.is_empty() {
        return remove(list, id);
    }
    let mut i = 0u32;
    while (i as usize) < list.items.len() {
        let item = &mut list.items[i as usize];
        if item.identity == id {
            item.label = String::from(label);
            return true;
        }
        i += 1;
    }
    false
}

#[test]
fn native_titles() {
    for (id, input, result, want) in [
        (
            2,
            " \u{0085} e\u{301}\0🦀 \u{3000}",
            true,
            vec!["one", "e\u{301}\0🦀", "duplicate"],
        ),
        (2, " \u{feff} ", true, vec!["one", "\u{feff}", "duplicate"]),
        (2, "\u{0085}\u{3000}", true, vec!["one", "duplicate"]),
        (9, "unmatched", false, vec!["one", "two", "duplicate"]),
        (u32::MAX, "same", true, vec!["same", "two", "duplicate"]),
    ] {
        let mut list = List {
            seed: true,
            items: vec![
                Row {
                    label: "one".into(),
                    identity: u32::MAX,
                },
                Row {
                    label: "two".into(),
                    identity: 2,
                },
                Row {
                    label: "duplicate".into(),
                    identity: 2,
                },
            ],
        };
        assert_eq!(revise(&mut list, id, input), result);
        assert_eq!(
            list.items
                .iter()
                .map(|x| x.label.as_str())
                .collect::<Vec<_>>(),
            want
        );
        assert!(list.seed);
    }
}
