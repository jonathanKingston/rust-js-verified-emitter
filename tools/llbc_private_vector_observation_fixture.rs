struct Task {
    id: u32,
    title: String,
}

struct Page {
    rows: Vec<Task>,
    next: u32,
}

fn make_page() -> Page {
    let mut rows = Vec::new();
    rows.push(Task {
        id: 7,
        title: String::from("🦀"),
    });
    rows.push(Task {
        id: 23,
        title: String::from("one\0two"),
    });
    Page { rows, next: 1 }
}

fn consume(row: &Task, selected: u32) -> u32 {
    if selected == 0 { row.id } else { selected }
}

pub fn observe(enabled: bool) -> u32 {
    let page = make_page();
    let mut result = page.next;
    let mut i = 0u32;
    while (i as usize) < page.rows.len() {
        let row = &page.rows[i as usize];
        let selected = if enabled { row.id } else { 0 };
        result = consume(row, selected);
        i += 1;
    }
    result
}

#[cfg(native_oracle)]
fn main() {
    assert_eq!(observe(false), 23);
    assert_eq!(observe(true), 23);
}
