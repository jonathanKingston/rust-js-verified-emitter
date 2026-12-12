import assert from "node:assert/strict";

// Invoke the public module from the getter/setter itself, while an outer
// operation owns captured identities. The exception crosses both frames.
function replay(api, mode, token) {
  const trace = [];
  let during = false, done = false, title = "old", next = 2;
  const row = {
    id: 1,
    get title() { return title; },
    set title(input) {
      title = input;
      trace.push("title");
      if (during) throw token;
    },
    get done() { return done; },
    set done(value) {
      done = value;
      trace.push("done");
      if (mode === "setter") nested();
    },
  };
  const tasks = [row, row];
  const model = { tasks, filter: 0,
    get next_id() { return next; },
    set next_id(v) { next = v; trace.push("counter"); },
  };

  function nested() {
    assert(!during);
    during = true;
    trace.push("enter");
    try {
      api.edit(model, 1, " 👋 ");
    } finally {
      trace.push("leave");
      during = false;
    }
  }

  Object.defineProperty(tasks, "push", {
    value(value) {
      assert.equal(this, tasks);
      Array.prototype.push.call(this, value);
      trace.push("push");
      nested();
    },
  });
  Object.defineProperty(tasks, "splice", {
    value(index, count) {
      assert.equal(this, tasks);
      assert.deepEqual([index, count], [0, 1]);
      Array.prototype.splice.call(this, index, count);
      trace.push("splice");
      return { get 0() { trace.push("removed"); nested(); } };
    },
  });
  const before = api.snapshot(model);
  let caught = false;
  try {
    if (mode === "setter") api.set_all(model, true);
    else if (mode === "splice") api.edit(model, 1, "");
    else api.dispatch(model, 0, 0, " 🦀 ");
  } catch (error) {
    assert.equal(error, token);
    caught = true;
    trace.push("caught");
  }
  assert(caught);
  assert(!during);
  assert.equal(next, 2);
  assert.equal(model.tasks, tasks);
  assert.equal(tasks[0], row);
  assert.equal(tasks.length, { setter: 2, splice: 1, push: 3 }[mode]);
  assert.equal(title, "👋");
  assert.equal(done, mode === "setter");
  if (mode === "push") assert.deepEqual(tasks[2], { id: 2, done: false, title: "🦀" });
  const committed = api.snapshot(model);
  assert.equal(api.edit(model, 1, "recovered"), true);
  assert.equal(title, "recovered");
  assert.equal(before.tasks[0].title, "old");
  assert.notEqual(before.tasks[0], before.tasks[1]);
  assert.equal(committed.tasks[0].title, "👋");
  return { trace, committed, recovered: api.snapshot(model) };
}

// An engine TypeError can follow a successful internal store. Do not
// hard-code engine diagnostics across platforms, compare on the same VM.
function rejected(api, mode) {
  const trace = [], first = { id: 1, title: "a", done: mode === "splice" };
  const last = { id: 2, title: "b", done: false };
  const tail = new Proxy(last, {
    set(t, k, v) {
      trace.push([k, v]);
      if (mode === "after") Reflect.set(t, k, v);
      return false;
    },
  });
  const tasks = [first, tail], model = { tasks, filter: 0, next_id: 3 };
  if (mode === "splice") Object.seal(tasks);
  if (mode === "counter") Object.freeze(model);
  if (mode === "array") Object.preventExtensions(tasks);
  let error;
  try {
    if (mode === "splice") api.clear_completed(model);
    else if (mode === "counter" || mode === "array") api.dispatch(model, 0, 0, "next");
    else api.set_all(model, true);
  } catch (e) { error = e; }
  assert.equal(error?.constructor, TypeError);
  assert.equal(model.next_id, 3);
  if (mode === "splice") {
    assert.equal(tasks[0], tail);
    assert.equal(tasks[1], tail);
  }
  if (mode === "counter") assert.deepEqual(tasks[2], { id: 3, done: false, title: "next" });
  if (mode === "array") assert.equal(tasks.length, 2);
  if (mode === "before" || mode === "after") {
    assert.deepEqual(trace, [["done", true]]);
    assert.equal(first.done, true);
    assert.equal(last.done, mode === "after");
  }
  return { mode, trace, error: error.message, first, last, ids: tasks.map(t => t.id) };
}

export function cleanup(legacy, api) {
  const checks = [];
  for (const mode of ["before", "after", "array", "counter", "splice"]) {
    const actual = rejected(api, mode);
    assert.deepEqual(actual, rejected(legacy, mode));
    checks.push(actual);
  }
  for (const mode of ["setter", "splice", "push"]) {
    for (const token of [new Error("Rust panic"), Object.freeze({}), Symbol("stop"), null, undefined, 0]) {
      const result = replay(api, mode, token);
      assert.deepEqual(result, replay(legacy, mode, token));
      assert.deepEqual(result.trace, [
        ...{ setter: ["done"], splice: ["splice", "removed"], push: ["push"] }[mode],
        "enter", "title", "leave", "caught", "title",
      ]);
      checks.push({ mode, token: token instanceof Error ? "Error" : String(token), ...result });
    }
  }
  return checks;
}
