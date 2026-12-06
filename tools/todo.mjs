import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { dispatch, new_model, view } from "../dist/todo.mjs";

const model = new_model();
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
  [2, 1, ""],
  [1, 1, ""],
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
  const changed = dispatch(model, action, id, title);
  const page = view(model);
  if (i === 0) assert.deepEqual(page.rows, [{ id: 1, done: false, title: "café 🦀" }]);
  const header = `${changed} ${page.active} ${page.total} ${page.filter}\n`;
  return header + page.rows.map(row =>
    `${row.id} ${row.done} ${Buffer.from(row.title).toString("hex")}\n`
  ).join("");
}).join("");
assert.equal(emitted, native);
assert.equal(view(model).total, 100);
assert.equal(view(model).rows.at(-1).id, 102);
const oldView = view(model);
assert.equal(dispatch(model, 1, 102, ""), true);
assert.equal(oldView.rows.at(-1).done, false);
assert.throws(() => dispatch(model, 0, 0, "\ud800"), /Invalid Rust value/);
assert.throws(() => view({ tasks: Array(1), next_id: 1, filter: 0 }), /Invalid Rust value/);
console.log("Todo native/JS parity passed for Unicode, filters, stable IDs, capacity, and owned rows.");
