import { update, update_mut } from "../dist/counter.mjs";
import { render } from "../dist/host.mjs";
import { dispatch, new_model, restore, snapshot, view } from "../dist/todo.mjs";
import { mount, on_event, unmount } from "../dist/todo-dom.mjs";
import { scan } from "../dist/scanner.mjs";

const next: number = update(4, true);
const mutated: number = update_mut(4, true);
const show: (count: number) => void = render;
const state: { phase: number; headings: number } = scan(Uint8Array.of(35, 32), 0, 0);

// @ts-expect-error Rust expects an integer-shaped number, not a string.
update("4", true);
// @ts-expect-error The action must be a boolean.
update(4, 1);
// @ts-expect-error The scanner borrows a Uint8Array, not a JavaScript array.
scan([35, 32], 0, 0);

const todo = new_model();
dispatch(todo, 0, 0, "Write the demo");
// @ts-expect-error filter tags are the members of the Rust enum
todo.filter = 99;
const taskTitle: string = view(todo).rows[0].title;
// @ts-expect-error Task titles are strings.
dispatch(todo, 0, 0, 42);

const savedTodo = snapshot(todo);
const restoredTodo: ReturnType<typeof new_model> = restore(savedTodo);
// @ts-expect-error A snapshot requires a version and next ID.
restore({ tasks: [] });

const browserApp = mount();
on_event(browserApp, 0, 1);
unmount(browserApp);
// @ts-expect-error The generated controller takes a numeric action code.
on_event(browserApp, "submit", 1);
// @ts-expect-error A domain model alone has no browser listener state.
unmount(todo);
