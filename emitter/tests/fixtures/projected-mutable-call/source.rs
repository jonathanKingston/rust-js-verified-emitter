#[derive(Debug, PartialEq, Eq)]
pub struct Task {
    id: u32,
    done: bool,
    title: String,
}

pub struct Counter {
    values: Vec<Task>,
    next: u32,
}

pub struct Parent {
    counter: Counter,
    other: Counter,
}

pub struct Event {
    title: String,
}

#[inline(never)]
fn prevent_default(event: &Event) {
    std::hint::black_box(event);
}

#[inline(never)]
fn value(event: &Event) -> String {
    String::from(event.title.as_str())
}

#[inline(never)]
fn change(counter: &mut Counter, raw: &str) -> bool {
    let title = raw.trim();
    if title.is_empty() || counter.next == 4_294_967_295_u32 {
        return false;
    }
    let id = counter.next;
    counter.values.push(Task {
        id,
        done: false,
        title: String::from(title),
    });
    counter.next += 1;
    true
}

pub fn submit(parent: &mut Parent, event: &Event) {
    prevent_default(event);
    let title = value(event);
    let changed = change(&mut parent.counter, title.as_str());
    if changed {
        parent.other.next = 7;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_nonempty_available_title_updates_the_two_distinct_fields() {
        let make_counter = |next| Counter {
            values: vec![],
            next,
        };
        let mut parent = Parent {
            counter: make_counter(3),
            other: make_counter(19),
        };

        submit(
            &mut parent,
            &Event {
                title: " \n ".to_owned(),
            },
        );
        assert_eq!(parent.counter.next, 3);
        assert!(parent.counter.values.is_empty());
        assert_eq!(parent.other.next, 19);

        submit(
            &mut parent,
            &Event {
                title: "Title".to_owned(),
            },
        );
        assert_eq!(parent.counter.next, 4);
        assert_eq!(
            parent.counter.values,
            [Task {
                id: 3,
                done: false,
                title: "Title".to_owned()
            }]
        );
        assert_eq!(parent.other.next, 7);

        parent.counter.next = u32::MAX;
        submit(
            &mut parent,
            &Event {
                title: "Still full".to_owned(),
            },
        );
        assert_eq!(parent.counter.next, u32::MAX);
        assert_eq!(
            parent.counter.values,
            [Task {
                id: 3,
                done: false,
                title: "Title".to_owned()
            }]
        );
    }
}
