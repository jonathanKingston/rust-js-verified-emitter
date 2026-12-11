import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const { clear_completed, decode, dispatch, edit, encode, new_model, restore, set_all, snapshot, view } =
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
    model = restore(decode(encode(snapshot(model))).value);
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

// The stored text is exactly JSON.stringify's, and decode reads only that form.
const chars = ["a", "é", "🦀", "\"", "\\", "/", " ", "\u007f", " ", "u", "0"];
for (let code = 0; code < 32; code++) chars.push(String.fromCharCode(code));
const numbers = [0, 1, 9, 10, 99, 100, 429496729, 429496730, 4294967289, 4294967295, 1000000000];
let seed = 7;
const next = n => (seed = (seed * 1103515245 + 12345) % 2147483648) % n;
const pick = values => values[next(values.length)];
for (let round = 0; round < 2000; round++) {
  const tasks = Array.from({ length: next(4) }, () => ({
    id: pick(numbers),
    completed: next(2) === 1,
    title: Array.from({ length: next(8) }, () => pick(chars)).join(""),
  }));
  const value = { version: pick(numbers), next_id: pick(numbers), tasks };
  const text = JSON.stringify(value);
  assert.equal(encode(value), text);
  assert.deepEqual(decode(text), { value });
}
const stored = String.raw`{"version":1,"next_id":3,"tasks":[{"id":1,"completed":false,"title":"a\"b\\"},{"id":2,"completed":true,"title":"\n"}]}`;
assert.deepEqual(decode(stored).value.tasks.map(task => task.title), ['a"b\\', "\n"]);
for (const invalid of [
  "", "{}", stored.slice(0, -1), `${stored} `, ` ${stored}`, JSON.stringify(JSON.parse(stored), null, 1),
  stored.replace('"version":1', '"version":01'),
  stored.replace('"version":1', '"version":4294967296'),
  stored.replace('"version":1', '"version":-1'),
  stored.replace('"version":1', '"version":'),
  stored.replace("false", "fals"),
  stored.replace(String.raw`\n`, String.raw`\u000A`),
  stored.replace(String.raw`\n`, String.raw`\x`),
  stored.replace('"a', "a"),
  stored.replace("}]}", "},]}"),
]) assert.equal(decode(invalid), null, invalid);
console.log("Todo snapshots encode as JSON.stringify does and decode only that form.");
