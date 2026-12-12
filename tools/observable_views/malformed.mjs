import assert from "node:assert/strict";

// Record stricter results explicitly. Never conflate an admission error
// with a thrown accessor or a valid source result.
function late(api, name) {
  const trace = [], token = {};
  const bad = { valueOf() { trace.push("convert"); throw token; } };
  const projection = name === "view" || name === "snapshot";
  const item = {
    get id() { trace.push("id"); return projection ? 1 : bad; },
    get done() { trace.push("done"); return false; },
    get completed() { trace.push("completed"); return false; },
    get title() { trace.push("title"); return projection ? bad : "a"; },
  };
  let reads = 0;
  const value = { version: 1, filter: 0, next_id: 2, get tasks() {
    trace.push("capture");
    return ++reads === 1 ? [] : [item];
  } };
  try {
    const result = api[name](value);
    assert(projection);
    assert.equal((result.rows ?? result.tasks)[0].title, bad);
    return { trace, outcome: "exposed" };
  } catch (error) {
    if (error === token) return { trace, outcome: "converted" };
    assert.equal(error.constructor, projection ? TypeError : RangeError);
    assert.equal(error.message, projection ? "Expected a Rust string slice" : "Expected a Rust u32");
    return { trace, outcome: "refused" };
  }
}

// Staging a copy and consuming a typed wire field have different failure
// points. An error in a later getter can preempt a staged validation error.
function ordered(api, name) {
  const trace = [], token = {};
  let captures = 0;
  function method() { trace.push("method"); throw token; }
  const rows = [
    { id: 1, done: false, completed: false, get title() {
      trace.push("bad title");
      return { replace: method, split: method };
    } },
    { get id() { trace.push("later"); throw token; }, done: false, completed: false, title: "x" },
  ];
  const input = { version: 1, filter: 0, next_id: 3, get tasks() {
    trace.push(++captures);
    return captures === 1 ? [] : rows;
  } };
  try { api[name](input); }
  catch (e) {
    if (e === token) return { trace, outcome: "original" };
    assert.equal(e.constructor, TypeError);
    assert.equal(e.message, "Expected a Rust string slice");
    return { trace, outcome: "refused" };
  }
  assert.fail("expected failure");
}

function impostor(api, name) {
  const trace = [], row = { id: 1, done: false, title: "x" };
  const fake = {
    get length() { trace.push("length"); return 1; },
    get 0() { trace.push("index"); return row; },
    push() { trace.push("push"); },
  };
  const model = { filter: 0, next_id: 2, get tasks() {
    trace.push("capture");
    return trace.length === 1 ? [] : fake;
  } };
  let outcome;
  try {
    outcome = name === "dispatch" ? api.dispatch(model, 0, 0, "x") : api.edit(model, 1, "new");
  } catch (e) {
    assert.equal(e.constructor, TypeError);
    assert.equal(e.message, "Invalid Rust value");
    outcome = "refused";
  }
  return { outcome, trace, row, next: model.next_id };
}

function revoked(mod, name, operation) {
  const { proxy, revoke } = Proxy.revocable([], {});
  revoke();
  let reads = 0;
  const model = { version: 1, next_id: 1, filter: 0, get tasks() {
    return ++reads === 1 ? [] : proxy;
  } };
  function diagnostic(f) {
    let caught;
    try { f(); } catch (e) { caught = e; }
    assert.equal(caught?.constructor, TypeError);
    return caught.message;
  }
  const message = diagnostic(() => name === "edit" ? mod.edit(model, 1, "x") : mod[name](model));
  assert.equal(message, diagnostic(() => operation(proxy)));
  assert.equal(reads, 2);
  return { message, reads };
}

export function malformed(legacy, api) {
  const result = [];
  for (const name of ["edit", "snapshot", "restore"]) {
    const before = revoked(legacy, name, p => p.length);
    const after = revoked(api, name, Array.isArray);
    result.push({ name, scenario: "revoked", before, after });
  }
  for (const name of ["dispatch", "edit"]) {
    const before = impostor(legacy, name), after = impostor(api, name);
    assert.equal(before.outcome, true);
    if (name === "dispatch") assert.equal(before.next, 3);
    else assert.equal(before.row.title, "new");
    assert.deepEqual(after, {
      outcome: "refused", trace: ["capture", "capture"],
      row: { id: 1, done: false, title: "x" }, next: 2,
    });
    result.push({ name, before, after });
  }
  for (const name of ["view", "snapshot", "restore", ...(api.encode ? ["encode"] : [])]) {
    const projection = name === "view" || name === "snapshot";
    const before = late(legacy, name), after = late(api, name);
    assert.equal(before.outcome, projection ? "exposed" : "converted");
    assert.equal(after.outcome, "refused");
    assert.deepEqual(before.trace, projection ? after.trace : [...after.trace, "convert"]);
    result.push({ name, before, after });
    const oldOrder = ordered(legacy, name), newOrder = ordered(api, name);
    const start = [1, 2, 3, "bad title"];
    if (projection) {
      assert.deepEqual(oldOrder, { trace: [...start, 4, 5, "later"], outcome: "original" });
      assert.deepEqual(newOrder, oldOrder);
    } else {
      assert.deepEqual(oldOrder, { trace: [...start, "method"], outcome: "original" });
      assert.deepEqual(newOrder, { trace: start, outcome: "refused" });
    }
    result.push({ name, scenario: "ordered", before: oldOrder, after: newOrder });
  }
  for (const mod of [legacy, api]) {
    const trap = { valueOf() { assert.fail("converted"); }, toString() { assert.fail("converted"); } };
    const model = mod.new_model();
    const invalid = { name: "TypeError", message: "Invalid Rust value" };
    for (const bad of [null, Object.create(model), { ...model, tasks: Array(1) },
      { ...model, next_id: trap }, { ...model, tasks: [{ id: 1, done: 0, title: "x" }] }])
      assert.throws(() => mod.edit(bad, trap, trap), invalid);
    assert.throws(() => mod.edit(model, trap, trap), { name: "RangeError", message: "Expected a Rust u32" });
    for (const s of ["\ud800", "\udc00", trap, new String("boxed")]) {
      assert.throws(() => mod.edit(model, 1, s), invalid);
      if (mod.decode) assert.throws(() => mod.decode(s), invalid);
    }
    assert.deepEqual(model, mod.new_model());
  }
  return result;
}
