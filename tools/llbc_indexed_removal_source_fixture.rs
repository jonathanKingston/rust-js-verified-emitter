pub struct Task {
    pub id: u32,
    pub done: bool,
    pub title: String,
}

pub struct Model {
    pub tasks: Vec<Task>,
}

fn change(model: &mut Model, id: u32, remove: bool) -> bool {
    let mut i = 0u32;
    while (i as usize) < model.tasks.len() {
        if model.tasks[i as usize].id == id {
            if remove {
                model.tasks.remove(i as usize);
            } else {
                model.tasks[i as usize].done = !model.tasks[i as usize].done;
            }
            return true;
        }
        i += 1;
    }
    false
}

pub fn remove(model: &mut Model, id: u32) -> bool {
    change(model, id, true)
}

pub fn toggle(model: &mut Model, id: u32) -> bool {
    change(model, id, false)
}

pub fn clear_completed(model: &mut Model) -> bool {
    let mut changed = false;
    let mut i = 0u32;
    while (i as usize) < model.tasks.len() {
        if model.tasks[i as usize].done {
            model.tasks.remove(i as usize);
            changed = true;
        } else {
            i += 1;
        }
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clear_retains_the_cursor_remove_is_first_match_and_toggle_keeps_the_row() {
        let row = |id, done| Task {
            id,
            done,
            title: id.to_string(),
        };
        let mut value = Model {
            tasks: vec![
                row(3, false),
                row(6, true),
                row(7, true),
                row(6, false),
                row(4, false),
            ],
        };
        assert!(clear_completed(&mut value));
        assert_eq!(
            value.tasks.iter().map(|t| t.id).collect::<Vec<_>>(),
            [3, 6, 4]
        );
        assert!(!clear_completed(&mut value));
        assert!(toggle(&mut value, 6));
        assert!(value.tasks[1].done);
        assert!(!toggle(&mut value, 9));
        assert!(remove(&mut value, 6));
        assert_eq!(value.tasks.iter().map(|t| t.id).collect::<Vec<_>>(), [3, 4]);
        assert!(!remove(&mut value, 6));
        value.tasks.push(row(3, true));
        assert!(remove(&mut value, 3));
        assert!(value.tasks[1].done);
    }
}
