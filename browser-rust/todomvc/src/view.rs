use crate::todo::{Filter, Model, Task, view};
use js_dom::{self as dom, DomError, Element, ScrollIntoViewOptions, ScrollLogicalPosition};

// The selectors, tags and attribute names in this file are literals, so a
// DOMException from them is a bug here. Stop with a Rust panic, as a missing
// element already does.
fn found(result: Result<Option<Element>, DomError>) -> Option<Element> {
    match result {
        Ok(node) => node,
        Err(_) => panic!("TodoMVC DOM call failed"),
    }
}

pub fn done(result: Result<(), DomError>) {
    match result {
        Ok(()) => {}
        Err(_) => panic!("TodoMVC DOM call failed"),
    }
}

pub fn required(selector: &str) -> Element {
    match found(dom::query_selector(selector)) {
        Some(node) => node,
        None => panic!("Missing TodoMVC element"),
    }
}

fn child(parent: &Element, selector: &str) -> Element {
    match found(parent.query_selector(selector)) {
        Some(node) => node,
        None => panic!("Missing TodoMVC child"),
    }
}

pub fn install() {
    required("#app").set_inner_html(r##"
<section class="todoapp" aria-label="Todo list">
  <header class="header">
    <h1>todos</h1>
    <form><input class="new-todo" placeholder="What needs to be done?" aria-label="New todo" autocomplete="off" autofocus></form>
  </header>
  <main class="main" id="main" hidden>
    <input class="toggle-all" id="toggle-all" type="checkbox">
    <label for="toggle-all">Mark all as complete</label>
    <ul class="todo-list"></ul>
  </main>
  <footer class="footer" id="footer" hidden>
    <span class="todo-count"><strong></strong><span></span></span>
    <ul class="filters">
      <li><a href="#/">All</a></li>
      <li><a href="#/active">Active</a></li>
      <li><a href="#/completed">Completed</a></li>
    </ul>
    <button class="clear-completed" type="button" hidden>Clear completed</button>
  </footer>
</section>
<footer class="info"><p>Double-click to edit a todo</p></footer>
"##);
}

fn new_row(id: u32) -> Element {
    let item = match dom::create_element("li") {
        Ok(item) => item,
        Err(_) => panic!("TodoMVC DOM call failed"),
    };
    item.set_data_id(id);
    item.set_inner_html(
        r#"
<div class="view">
  <input class="toggle" type="checkbox">
  <label></label>
  <button class="destroy" type="button" aria-label="Delete todo"></button>
</div>
<input class="edit" aria-label="Edit todo" autocomplete="off">
"#,
    );
    item
}

fn update_row(item: &Element, task: &Task, editing: bool) {
    let class = if editing {
        if task.done {
            "completed editing"
        } else {
            "editing"
        }
    } else if task.done {
        "completed"
    } else {
        ""
    };
    done(item.set_attribute("class", class));
    let title = task.title.as_str();
    let toggle = child(item, ".toggle");
    toggle.set_checked(task.done);
    done(toggle.set_attribute("aria-label", title));
    child(item, "label").set_text_content(title);
    if editing {
        let input = child(item, ".edit");
        input.set_value(title);
        done(input.focus());
        let mut options = ScrollIntoViewOptions::new();
        options.set_block(ScrollLogicalPosition::Nearest);
        input.scroll_into_view_with_scroll_into_view_options(&options);
    }
}

// The model orders rows by stable increasing IDs. Keep nodes for rows
// that remain visible so the browser keeps focus and active input elements.
fn reconcile_row(
    list: &Element,
    task: &Task,
    editing: bool,
    mut candidate: Option<Element>,
) -> Option<Element> {
    loop {
        match candidate {
            None => {
                let row = new_row(task.id);
                done(list.append_with_node_1(&row));
                update_row(&row, task, editing);
                return None;
            }
            Some(item) => {
                let id = item.data_id();
                if id < task.id {
                    candidate = item.next_element_sibling();
                    item.remove();
                } else if task.id < id {
                    let row = new_row(task.id);
                    done(list.insert_before(&row, &item));
                    update_row(&row, task, editing);
                    return Some(item);
                } else {
                    update_row(&item, task, editing);
                    return item.next_element_sibling();
                }
            }
        }
    }
}

fn remove_remaining(mut candidate: Option<Element>) {
    loop {
        match candidate {
            Some(item) => {
                candidate = item.next_element_sibling();
                item.remove();
            }
            None => return,
        }
    }
}

fn select_filter(selector: &str, selected: bool) {
    let link = required(selector);
    if selected {
        done(link.set_attribute("class", "selected"));
        done(link.set_attribute("aria-current", "page"));
    } else {
        done(link.set_attribute("class", ""));
        done(link.set_attribute("aria-current", "false"));
    }
}

fn select_filters(filter: Filter) {
    let mut all = false;
    let mut active = false;
    let mut completed = false;
    match filter {
        Filter::All => all = true,
        Filter::Active => active = true,
        Filter::Completed => completed = true,
    }
    select_filter("a[href='#/']", all);
    select_filter("a[href='#/active']", active);
    select_filter("a[href='#/completed']", completed);
}

pub fn render(model: &Model, editing: &Option<u32>) {
    let page = view(model);
    let empty = page.total == 0;
    required("#main").set_hidden(empty);
    required("#footer").set_hidden(empty);
    required(".clear-completed").set_hidden(page.active == page.total);
    required(".toggle-all").set_checked(!empty && page.active == 0);
    required(".todo-count strong").set_number_text(page.active);
    let suffix = if page.active == 1 {
        " item left"
    } else {
        " items left"
    };
    required(".todo-count span").set_text_content(suffix);
    select_filters(page.filter);

    let list = required(".todo-list");
    let mut candidate = list.first_element_child();
    let mut i = 0u32;
    while (i as usize) < page.rows.len() {
        let task = &page.rows[i as usize];
        let active_edit = match *editing {
            Some(id) => id == task.id,
            None => false,
        };
        candidate = reconcile_row(&list, task, active_edit, candidate);
        i += 1;
    }
    remove_remaining(candidate);
}
