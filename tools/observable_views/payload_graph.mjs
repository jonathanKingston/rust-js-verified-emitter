import assert from "node:assert/strict";

// Fixtures describe callers. All actions run against actual exported modules.
const circle = _0 => ({ $tag: "Circle", _0 });
const rect = (w, h) => ({ $tag: "Rect", w, h });
const empty = () => ({ $tag: "Empty" });
const draw = (_0, _1) => ({ $tag: "Draw", _0, _1 });
const signal = ($tag, after) => ({ $tag: "Signal", light: { $tag }, after });

function events(api, [method, args, mode], stop) {
  const trace = [], counts = new Map(), token = Object.freeze({});
  const tick = event => {
    trace.push(event);
    if (trace.length === stop) throw token;
    const n = 1 + (counts.get(event) ?? 0);
    counts.set(event, n);
    return n;
  };
  const objects = structuredClone(args);
  let commits = 0, depth = 0;
  const wrap = (label, source) => new Proxy(source, {
    getOwnPropertyDescriptor(target, k) {
      tick(label + ".own." + k);
      return Reflect.getOwnPropertyDescriptor(target, k);
    },
    ownKeys(target) {
      tick(label + ".keys");
      if (mode === "keys" && label === "0") {
        target.w = 0;
        commits++;
        tick("stored");
      }
      return Reflect.ownKeys(target);
    },
    get(target, k, receiver) {
      const n = tick(label + ".get." + k);
      if (mode === "swap" && label === "0" && k === "_0")
        return wrap("child" + n, n === 1 ? empty() : n === 2 ? rect(1, 2) : rect(10 * n, 7));
      if (mode === "reenter" && label === "0" && k === "_0" && n === 4) {
        depth++;
        try {
          tick("enter");
          target._0 = api.perimeter(wrap("nested", rect(5, 6)));
          commits++;
          tick("stored");
        } finally {
          depth--;
          tick("leave");
        }
      }
      if (mode === "retag" && label === "1" && k === "$tag" && n > 2) return "Empty";
      if (mode === "flip" && k === "_1") return n % 2 === 1;
      const value = Reflect.get(target, k, receiver);
      if (typeof value === "number" && mode === "change") return n;
      if (typeof value === "object") return wrap(label + "." + k, value);
      return value;
    },
  });
  const input = objects.map((o, i) => wrap(String(i), o));
  if (mode === "alias") input[1] = input[0];
  let outcome;
  try {
    outcome = ["return", api[method](...input)];
  } catch (error) {
    if (error === token) outcome = ["throw", "original"];
    else {
      assert.equal(error.constructor, Error);
      assert.equal(error.message, "Rust panic");
      outcome = ["panic"];
    }
  }
  assert.equal(depth, 0);
  return { trace, outcome, objects, commits };
}

export function graph(legacy, live) {
  const histories = [];
  for (const shape of [circle(7), circle(0xffffffff), rect(0, 5), rect(1, 7), empty()]) {
    for (const op of ["perimeter", "reshape"]) {
      for (const mode of ["stable", "change"]) histories.push([op, [shape], mode]);
    }
    for (const other of [circle(3), rect(0, 7), empty()]) {
      for (const mode of ["stable", "change"]) histories.push(["pair", [shape, other], mode]);
    }
    for (const flag of [true, false]) {
      for (const mode of ["stable", "change", "flip"]) histories.push(["score", [draw(shape, flag)], mode]);
    }
  }
  for (const tag of ["Red", "Amber", "Green"])
    for (const after of [0, 1, 0xffffffff])
      for (const mode of ["stable", "change"]) histories.push(["score", [signal(tag, after)], mode]);
  histories.push(
    ["pair", [circle(3), rect(0, 2)], "retag"],
    ["pair", [circle(3), empty()], "alias"],
    ["pair", [circle(-0), circle(-0)], "stable"],
    ["reshape", [circle(-0)], "stable"],
    ["pair", [rect(4, 6), empty()], "keys"],
    ["score", [draw(empty(), true)], "swap"],
    ["score", [{ $tag: "Quit" }], "stable"],
    ["perimeter", [circle(1)], "reenter"],
  );
  return compareHistories(legacy, live, histories);
}

export function compareHistories(legacy, live, histories) {
  return histories.map(history => {
    const label = JSON.stringify(history);
    const expected = events(legacy, history);
    assert.deepEqual(events(live, history), expected, label);
    for (let i = 1; i <= expected.trace.length; i++) {
      const cut = events(legacy, history, i);
      assert.deepEqual(cut.outcome, ["throw", "original"]);
      assert.deepEqual(cut.trace.slice(0, i), expected.trace.slice(0, i));
      assert.deepEqual(events(live, history, i), cut, label + " cut " + i);
    }
    return { history, ...expected };
  });
}
