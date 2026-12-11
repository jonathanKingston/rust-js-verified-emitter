import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const { clear_completed, dispatch, edit, new_model, restore, set_all, snapshot, view } =
  await import(process.argv[3] ? pathToFileURL(process.argv[3]) : new URL("../dist/todo.mjs", import.meta.url));

let model = new_model();
const actions = [
  [0, 0, "\u00a0café 🦀\u0085"],
  [0, 0, "  "],
  [0, 0, "\ufeffkeep BOM"],
  [0, 0, "界".repeat(200)],
  [0, 0, "界".repeat(201)],
  [1, 1, ""],
  [3, 1, ""],
  [3, 2, ""],
  [3, 99, ""],
  [4, 0, ""],
  [2, 1, ""],
  [1, 1, ""],
  [3, 0, ""],
  [5, 3, "  Edited 🦀  "],
  [5, 2, "  "],
  [6, 1, ""],
  [6, 1, ""],
  [3, 2, ""],
  [7, 0, ""],
  [3, 0, ""],
  ...Array.from({ length: 110 }, (_, i) => [0, 0, `Task ${i}`]),
  [2, 50, ""],
  [0, 0, "Next ID"],
  [99, 0, ""],
];
const native = execFileSync(process.argv[2], {
  input: actions.map(action => action.join("\t") + "\n").join(""),
  encoding: "utf8",
});
const emitted = actions.map(([action, id, title], i) => {
  let changed = false;
  if (action === 4) {
    model = restore(JSON.parse(JSON.stringify(snapshot(model))));
  } else if (action === 5) {
    changed = edit(model, id, title);
  } else if (action === 6) {
    changed = set_all(model, id === 1);
  } else if (action === 7) {
    changed = clear_completed(model);
  } else {
    changed = dispatch(model, action, id, title);
  }
  const page = view(model);
  if (i === 0) assert.deepEqual(page.rows, [{ id: 1, done: false, title: "café 🦀" }]);
  const header = `${changed} ${page.active} ${page.total} ${page.filter}\n`;
  return header + page.rows.map(row =>
    `${row.id} ${row.done} ${Buffer.from(row.title).toString("hex")}\n`
  ).join("");
}).join("");
assert.equal(emitted, native);
assert.equal(view(model).total, 110);
assert.equal(view(model).rows.at(-1).id, 115);
const oldView = view(model);
assert.equal(dispatch(model, 1, 115, ""), true);
assert.equal(oldView.rows.at(-1).done, false);
assert.throws(() => dispatch(model, 0, 0, "\ud800"), /Invalid Rust value/);
assert.throws(() => view({ tasks: Array(1), next_id: 1, filter: 0 }), /Invalid Rust value/);
assert.throws(() => view({ ...model, filter: 99 }), /Invalid Rust value/);
console.log("Todo native/JS parity passed for Unicode, edit, bulk completion, filters, stable IDs, and owned rows.");

const saved = snapshot(model);
assert.equal(saved.version, 1);
assert.equal(saved.next_id, 116);
assert.equal(saved.tasks.at(-1).completed, true);
dispatch(model, 1, 115, "");
assert.equal(saved.tasks.at(-1).completed, true);

const task = { id: 1, completed: true, title: "  café 🦀  " };
const sample = { version: 1, next_id: 2, tasks: [task] };
const restored = restore(sample);
assert.deepEqual(view(restored).rows, [{ id: 1, done: true, title: "café 🦀" }]);
dispatch(restored, 1, 1, "");
assert.equal(task.completed, true);
for (const invalid of [
  { ...sample, version: 2 },
  { ...sample, next_id: 0 },
  { ...sample, next_id: 1 },
  { ...sample, tasks: [{ ...task, id: 0 }] },
  { ...sample, tasks: [task, task] },
  { ...sample, tasks: [{ ...task, id: 2 }, task], next_id: 3 },
  { ...sample, tasks: [{ ...task, title: " " }] },
]) assert.deepEqual(restore(invalid), new_model());
assert.throws(() => restore({ ...sample, tasks: [{ ...task, completed: 1 }] }), /Invalid Rust value/);
assert.equal(dispatch(restore({ ...sample, next_id: 0xffffffff }), 0, 0, "No wrap"), false);
console.log("Todo snapshots passed native/JS replay, copy isolation, and invalid-data recovery.");
