import assert from "node:assert/strict";

// Pin the exact point of failure. An ordinary length getter may still throw
// its own token. Converting the getter's result is a distinct user call.
function probe(api, name, badCapture, bad) {
  const trace = [], token = Object.freeze({});
  let captures = 0;
  const row = { id: 1, done: true, completed: false, title: "a" };
  const rows = [row];
  const input = { version: 1, next_id: 2, filter: 0, get tasks() {
    const id = ++captures;
    trace.push("capture" + id);
    return new Proxy(rows, {
      get(o, key, receiver) {
        trace.push(String(key));
        if (key === "length" && id === badCapture) {
          if (bad === "throw") throw token;
          if (bad === "object") return { valueOf() { trace.push("convert"); throw token; } };
          return bad;
        }
        return Reflect.get(o, key, receiver);
      },
    });
  } };
  let outcome;
  try {
    const args = name === "edit" ? [1, "x"] : name === "set_all" ? [false] : [];
    outcome = ["return", api[name](input, ...args)];
  } catch (error) {
    if (error === token) outcome = ["throw", "original"];
    else {
      assert.equal(error.constructor, TypeError);
      assert.equal(error.message, "Invalid Rust value");
      outcome = ["invalid"];
    }
  }
  return { trace, outcome, length: rows.length, row };
}

export function lengths(legacy, api) {
  const cases = [];
  for (const name of ["edit", "set_all", "clear_completed", "snapshot", "view", "restore",
    ...(Object.hasOwn(api, "encode") ? ["encode"] : [])]) {
    for (const n of name === "clear_completed" ? [1, 2, 3, 4] : [1, 2, 3]) {
      const before = probe(legacy, name, n, "object");
      const after = probe(api, name, n, "object");
      assert.deepEqual(before.outcome, ["throw", "original"]);
      assert.deepEqual(after.outcome, ["invalid"]);
      assert.deepEqual(before.trace, [...after.trace, "convert"]);
      assert.equal(after.length, 1);
      assert.equal(after.row.title, "a");
      assert.equal(after.row.done, true);
      const thrown = probe(api, name, n, "throw");
      assert.deepEqual(thrown, probe(legacy, name, n, "throw"));
      assert.deepEqual(thrown.outcome, ["throw", "original"]);
      for (const bad of [-1, 0.5, NaN, 1n, "0", Number.MAX_SAFE_INTEGER + 1])
        assert.deepEqual(probe(api, name, n, bad), after);
      cases.push({ name, n, before, after });
    }
    // A wide late observation is still a valid numeric comparison. The
    // subsequent indexed capture uses its own freshly observed length.
    assert.deepEqual(probe(api, name, 2, 2 ** 32), probe(legacy, name, 2, 2 ** 32));
  }
  return cases;
}
