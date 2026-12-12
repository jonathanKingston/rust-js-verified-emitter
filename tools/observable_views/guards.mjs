import assert from "node:assert/strict";

// The established live API rereads u32 properties between the integer and
// range predicates. Invalid values can therefore arrive *after* the first
// check. Do not call user-provided conversion methods for a fresh bound.
function receiver(api, name, field, occurrence, bad) {
  const trace = [];
  let count = 0;
  const object = { valueOf() { trace.push("convert"); return 1; } };
  const row = { id: 1, done: name === "clear_completed", title: "x" };
  const tasks = [row];
  const input = { tasks, filter: 0, next_id: 2 };
  Object.defineProperty(field === "id" ? row : input, field, {
    get() { trace.push(++count); return count === occurrence ? (bad ?? object) : field === "id" ? 1 : 2; },
  });
  let outcome;
  try { outcome = name === "edit" ? api.edit(input, 1, "write") : api[name](input, true); }
  catch (err) { outcome = [err.name, err.message]; }
  return { trace, outcome, count: tasks.length, done: row.done, title: row.title };
}

// The source reads next_id for the maximum check, for the new row, and
// again after push. A failure on the last read cannot undo that push.
function append(api, occurrence, invalid) {
  let count = 0;
  const trace = [], tasks = [];
  const value = invalid === "object"
    ? { valueOf() { trace.push("convert"); return 1; } }
    : invalid;
  const model = {
    filter: 0, get tasks() { trace.push("tasks"); return tasks; },
    get next_id() { trace.push(++count); return count === occurrence ? value : 2; },
    set next_id(id) { trace.push(["write", id]); },
  };
  let outcome;
  try { outcome = api.dispatch(model, 0, 0, " a "); }
  catch (e) { outcome = [e.name, e.message]; }
  return { trace, outcome, rows: tasks.map(t => [t.id === value ? "invalid" : t.id, t.done, t.title]) };
}

const invalid = ["TypeError", "Invalid Rust value"];
export function guards(legacy, api) {
  const cases = [];
  for (const name of ["set_all", "clear_completed"]) {
    for (const field of ["next_id", "id"]) {
      for (const n of [2, 3]) {
        const before = receiver(legacy, name, field, n);
        assert(before.trace.includes("convert"));
        assert.equal(before.outcome, true);
        const after = receiver(api, name, field, n);
        assert.deepEqual(after, {
          trace: n === 2 ? [1, 2] : [1, 2, 3],
          outcome: invalid, count: 1, done: name === "clear_completed", title: "x",
        });
        cases.push({ name, field, n, before, after });
      }
    }
  }
  // Each would slip through a guard checking only one bound of this read.
  for (const field of ["id", "next_id"]) {
    for (const [n, bad] of [[1, -1], [1, 2 ** 32], [2, 2 ** 32], [3, -1]]) {
      const before = receiver(legacy, "edit", field, n, bad);
      assert.equal(before.title, "write");
      const after = receiver(api, "edit", field, n, bad);
      assert.deepEqual(after, {
        trace: [1, 2, 3].slice(0, n), outcome: invalid, count: 1, done: false, title: "x",
      });
      cases.push({ name: "edit", field, n, bad, before, after });
    }
  }
  for (const n of [4, 5, 6]) {
    for (const bad of ["object", -1, 2.5, 4294967296, "2"]) {
      const before = append(legacy, n, bad);
      const after = append(api, n, bad);
      assert.deepEqual(after.outcome, ["RangeError", "Expected a Rust u32"]);
      assert.deepEqual(after.trace, ["tasks", 1, 2, 3, 4, 5, "tasks", 6].slice(0, n === 6 ? 8 : n + 1));
      assert.deepEqual(after.rows, n === 6 ? [[2, false, "a"]] : []);
      if (n === 5) assert.deepEqual(before.rows, [["invalid", false, "a"]]);
      if (n === 6 && bad === "object") assert(before.trace.includes("convert"));
      cases.push({ name: "dispatch", n, bad, before, after });
    }
  }
  return cases;
}
