use crate::todo::{Model, Task, view};
use js_dom::{self as dom, Element};

pub fn required(selector: &str) -> Element {
    match dom::query(selector) {
        Some(node) => node,
        None => panic!("Missing TodoMVC element"),
    }
}

fn child(parent: &Element, selector: &str) -> Element {
    match parent.query_in(selector) {
        Some(node) => node,
        None => panic!("Missing TodoMVC child"),
    }
}

pub fn install() {
    required("#app").set_markup(r##"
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

fn row(list: &Element, task: &Task, editing: bool) {
    let item = dom::create("li");
    item.set_id(task.id);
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
    item.set_attribute("class", class);
    item.set_markup(
        r#"
<div class="view">
  <input class="toggle" type="checkbox">
  <label></label>
  <button class="destroy" type="button" aria-label="Delete todo"></button>
</div>
<input class="edit" aria-label="Edit todo" autocomplete="off">
"#,
    );
    let title = task.title.as_str();
    let toggle = child(&item, ".toggle");
    toggle.set_checked(task.done);
    toggle.set_attribute("aria-label", title);
    child(&item, "label").set_text(title);
    list.append(&item);
    if editing {
        let input = child(&item, ".edit");
        input.set_value(title);
        input.focus();
    }
}

fn select_filter(selector: &str, selected: bool) {
    let link = required(selector);
    if selected {
        link.set_attribute("class", "selected");
        link.set_attribute("aria-current", "page");
    } else {
        link.set_attribute("class", "");
        link.set_attribute("aria-current", "false");
    }
}

pub fn render(model: &Model, editing: u32) {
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
    required(".todo-count span").set_text(suffix);
    select_filter("a[href='#/']", page.filter == 0);
    select_filter("a[href='#/active']", page.filter == 1);
    select_filter("a[href='#/completed']", page.filter == 2);

    let list = required(".todo-list");
    list.set_markup("");
    let mut i = 0u32;
    while (i as usize) < page.rows.len() {
        let task = &page.rows[i as usize];
        row(&list, task, editing == task.id);
        i += 1;
    }
}
