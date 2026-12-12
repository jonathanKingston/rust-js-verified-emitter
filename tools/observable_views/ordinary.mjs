import assert from "node:assert/strict";

// Include enumeration order as well as values. Retain references across
// operations to distinguish a live write from rebuilding an equal object.
function history(api) {
  const model = api.new_model(), rows = model.tasks;
  const title = "👩‍👦 e\u0301\0";
  assert.equal(api.dispatch(model, 0, 0, " " + title + "\u0085"), true);
  const task = rows[0];
  assert.equal(task.title, title);
  const saved = api.snapshot(model), view = api.view(model);
  const copy = api.restore(saved);
  assert.deepEqual(copy, model);
  assert.notEqual(copy.tasks, rows);
  assert.notEqual(copy.tasks[0], task);
  assert.notEqual(view.rows[0], task);
  const history = [saved, view, copy];
  if (api.encode) {
    const encoded = api.encode(saved), decoded = api.decode(encoded);
    assert.deepEqual(decoded, { value: saved });
    assert.notEqual(decoded.value.tasks[0], saved.tasks[0]);
    assert.equal(api.decode(encoded + "x"), null);
    history.push(encoded, decoded);
  }
  rows.push(task);
  task.id = -0;
  assert.equal(api.edit(model, 0, "new"), true);
  assert.equal(rows[1], task);
  assert.equal(rows[1].title, "new");
  assert.equal(api.dispatch(model, 1, 0, ""), true);
  assert.equal(task.done, true);
  assert.equal(saved.tasks[0].title, title);
  assert.equal(copy.tasks[0].title, title);
  assert.equal(view.rows[0].done, false);
  const aliased = api.view(model);
  assert.notEqual(aliased.rows[0], aliased.rows[1]);
  assert(Object.is(aliased.rows[1].id, -0));
  assert.equal(api.set_all(model, true), false);
  assert.equal(api.clear_completed(model), true);
  assert.equal(model.tasks, rows);
  assert.deepEqual(rows, []);
  history.push(aliased, model);
  return history.map(v => JSON.stringify(v));
}

export function ordinary(before, after) {
  const records = history(after);
  assert.deepEqual(records, history(before));
  return records;
}
