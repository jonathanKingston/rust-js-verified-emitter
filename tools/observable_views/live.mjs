// Each replay gets a fresh graph, including fresh traps and exception tokens.
// Inspect the backing records only. Reading a proxy to compare final states
// would add observations after the original call.
import assert from "node:assert/strict";

const actions = [
  ["dispatch", 0, 0, " 🦀 "], ["dispatch", 1, 1, ""], ["dispatch", 2, 1, ""],
  ["dispatch", 3, 1, ""], ["dispatch", 99, 1, ""],
  ["edit", 1, "\u0085e\u0301\0 "], ["edit", 1, " "], ["edit", 3, "x"],
  ["set_all", true], ["clear_completed"], ["view"], ["snapshot"], ["restore"],
];

function run(api, [name, ...args], mode, stop = 0) {
  const saved = name === "restore" || name === "encode";
  const token = Object.freeze({}), trace = [], calls = new Map(), labels = new Map();
  const tick = event => {
    trace.push(event);
    if (trace.length === stop) throw token;
    assert(trace.length < 512, "unbounded observation schedule");
    const n = (calls.get(event) ?? 0) + 1;
    calls.set(event, n);
    return n;
  };
  const logValue = value => labels.get(value) ?? value;
  const monitor = (object, label) => {
    const receiver = new Proxy(object, {
      getOwnPropertyDescriptor(o, key) {
        tick(label + ".own." + String(key));
        return Reflect.getOwnPropertyDescriptor(o, key);
      },
      has(o, key) {
        tick(label + ".has." + String(key));
        return Reflect.has(o, key);
      },
      get(o, key, receiver) {
        const n = tick(label + ".get." + String(key));
        if (mode === "change") {
          if (label === "a") {
            if (key === "title") return " \u0085🚀" + n + " ";
            if (key === "done" || key === "completed") return n % 2 === 0;
            if (key === "id" && n > 3) return 1 + n % 2;
          }
          if (key === "filter") return (n - 1) % 3;
          if (key === "next_id") return 3 + n;
        }
        if (key === "tasks" && n > 1) {
          if (mode === "swap") return n % 2 ? other : tasks;
          if (mode === "short" && n === 3) return [];
        }
        if (mode === "reenter" && label === "a" && key === "id" && n === 4) {
          tick("enter");
          // A getter may edit the vector between capturing the row and
          // using it. The outer reference must still identify the old row.
          if (saved) {
            rows[0] = b;
            first.title = "changed";
          } else {
            api.dispatch(model, 2, 1, "");
          }
          tick("resume");
        }
        return Reflect.get(o, key, receiver);
      },
      set(o, key, value, receiver) {
        tick([label, "set", key, logValue(value)]);
        const ok = Reflect.set(o, key, value, receiver);
        tick(label + ".afterSet." + String(key));
        return ok;
      },
      defineProperty(o, key, desc) {
        tick([label, "define", key, logValue(desc.value)]);
        const ok = Reflect.defineProperty(o, key, desc);
        tick(label + ".afterDefine." + String(key));
        return ok;
      },
      deleteProperty(o, key) {
        tick(label + ".delete." + String(key));
        const ok = Reflect.deleteProperty(o, key);
        tick(label + ".afterDelete." + String(key));
        return ok;
      },
    });
    labels.set(receiver, label);
    return receiver;
  };
  const flag = saved ? "completed" : "done";
  const first = { id: 1, [flag]: name === "clear_completed", title: "é" };
  const second = { id: 2, [flag]: true, title: "two" };
  const a = monitor(first, "a"), b = monitor(second, "b");
  const rows = mode === "alias" ? [a, a, b] : [a, b];
  const otherRows = [b, a];
  const tasks = monitor(rows, "rows"), other = monitor(otherRows, "other");
  const root = saved ? { version: 1, next_id: 3, tasks }
    : { tasks, next_id: 3, filter: name === "view" ? 1 : 0 };
  const model = monitor(root, "root");
  let outcome;
  try {
    const result = api[name](model, ...args);
    outcome = ["return", result];
  } catch (error) {
    if (error === token) outcome = ["throw", "original"];
    else if (error?.constructor === Error && error.message === "Rust panic")
      outcome = ["panic"];
    else throw error;
  }
  const state = { first, second, rows: rows.map(logValue), other: otherRows.map(logValue),
    next: root.next_id, filter: root.filter };
  return { trace, state, outcome };
}

export function live(before, after) {
  const cases = [...actions];
  if (Object.hasOwn(before, "encode")) cases.push(["encode"]);
  const results = [];
  for (const action of cases) {
    for (const mode of ["stable", "change", "swap", "alias", "short", "reenter"]) {
      const label = JSON.stringify([action, mode]);
      const expected = run(before, action, mode);
      assert.deepEqual(run(after, action, mode), expected, label);
      // A cut after a successful store can leave the array partly updated.
      // A caught sentinel must retain identity even across nested invocation.
      for (let n = 1; n <= expected.trace.length; n++) {
        const prefix = run(before, action, mode, n);
        assert.deepEqual(prefix.outcome, ["throw", "original"], label);
        assert.deepEqual(prefix.trace, expected.trace.slice(0, n), label);
        assert.deepEqual(run(after, action, mode, n), prefix, label + " cut " + n);
      }
      results.push({ action, mode, ...expected });
    }
  }
  return results;
}
