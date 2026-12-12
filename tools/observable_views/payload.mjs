// The owned boundary captures in schema order. Deliberately keep legacy
// rereads visible in the evidence, including failures and alias side effects.
import assert from "node:assert/strict";

export function probe(api, scenario) {
  const trace = [], sentinel = Object.freeze({}), counts = new Map();
  const source = { $tag: "Circle", _0: 7 };
  const watch = (label, target) => new Proxy(target, {
    ownKeys(o) {
      trace.push(label + ".keys");
      if (scenario === "keys-throw") throw sentinel;
      return Reflect.ownKeys(o);
    },
    getOwnPropertyDescriptor(o, k) {
      trace.push(label + ".own." + k);
      return Reflect.getOwnPropertyDescriptor(o, k);
    },
    get(o, k) {
      const name = label + ".get." + k;
      const n = (counts.get(name) ?? 0) + 1;
      counts.set(name, n);
      trace.push(name);
      if (scenario === "cross" && label === "t" && k === "_0" && n === 1) {
        source._0 = 10;
        trace.push("write s");
      }
      if (k === "_0" && label === "s") {
        if (scenario === "first-throw" || (n === 2 && scenario === "late-throw")) throw sentinel;
        if (scenario === "change" || scenario === "alias") return n;
        if (scenario === "reenter" && n === 1) {
          trace.push("enter");
          o._0 = api.perimeter({ $tag: "Rect", w: 2, h: 3 });
          trace.push("resume");
        }
        if (scenario === "coercive" && n === 2)
          return { valueOf() { trace.push("convert"); throw sentinel; } };
      }
      if (k === "$tag" && n === 2 && scenario === "retag") return "Empty";
      return Reflect.get(o, k);
    },
  });
  const s = watch("s", source);
  let outcome;
  try {
    let result;
    if (scenario === "alias") result = api.pair(s, s);
    else if (scenario === "cross") result = api.pair(s, watch("t", { $tag: "Circle", _0: 2 }));
    else if (scenario === "second-throw" || scenario === "first-throw") {
      const later = { get $tag() { trace.push("second"); throw sentinel; } };
      result = api.pair(s, later);
    } else if (scenario === "nested") {
      result = api.score(watch("e", { $tag: "Draw", _0: s, _1: true }));
    } else result = api.perimeter(s);
    outcome = ["return", result];
  } catch (e) {
    assert.equal(e, sentinel, scenario + " must propagate the original exception");
    outcome = ["throw", "original"];
  }
  return { trace, outcome };
}

export function payload(legacy, api) {
  const rows = [];
  const read = "s.get._0", tag = "s.get.$tag";
  const own = ["s.own.$tag", tag, "s.own._0", read];
  const keys = ["s.keys", "s.own.$tag", "s.own._0"];
  const checked = [...own, read, read, ...keys], copied = [...own, ...keys];
  function row(scenario, oldTrace, newTrace, a, b = a) {
    const before = probe(legacy, scenario), after = probe(api, scenario);
    const expected = n => n === null ? ["throw", "original"] : ["return", n];
    assert.deepEqual(before, { trace: oldTrace, outcome: expected(a) }, scenario + " legacy");
    assert.deepEqual(after, { trace: newTrace, outcome: expected(b) }, scenario + " owned");
    rows.push({ scenario, before, after });
  }
  const old = [...checked, tag, read];
  row("stable", old, copied, 14);
  row("first-throw", own, own, null);
  row("second-throw", [...checked, "second"], [...copied, "second"], null);
  row("keys-throw", [...own, read, read, "s.keys"], [...own, "s.keys"], null);
  row("reenter", [...own, "enter", "resume", read, read, ...keys, tag, read],
    [...own, "enter", "resume", ...keys], 10);
  row("change", old, copied, 8, 2);
  row("late-throw", [...own, read], copied, null, 14);
  row("alias", [...checked, ...checked, tag, tag, read, read], [...copied, ...copied], 15, 3);
  const other = xs => xs.map(x => "t" + x.slice(1));
  const second = [...other(own), "write s"];
  row("cross", [...checked, ...second, ...other([read, read, ...keys]), tag, ...other([tag]),
    read, ...other([read])], [...copied, ...second, ...other(keys)], 12, 9);
  row("coercive", [...own, read, "convert"], copied, null, 14);
  row("retag", [...checked, tag], copied, 0, 14);
  const start = ["e.own.$tag", "e.get.$tag", "e.own._0", "e.get._0"];
  const end = ["e.own._1", "e.get._1", "e.keys", "e.own.$tag", "e.own._0", "e.own._1"];
  row("nested", [...start, ...checked, ...end, "e.get.$tag", "e.get._0", tag,
    "e.get._1", "e.get._0", read], [...start, ...copied, ...end], 7);
  const shape = Object.freeze({ $tag: "Circle", _0: 7 });
  for (const mod of [legacy, api]) {
    assert.equal(mod.pair(shape, shape), 14);
    const a = mod.reshape(shape), b = mod.reshape(shape);
    assert.deepEqual(a, { $tag: "Rect", w: 7, h: 7 });
    assert.notEqual(a, b);
    a.w = 0;
    assert.equal(b.w, 7);
    const bad = { valueOf() { assert.fail("coercion"); } };
    const invalid = { name: "TypeError", message: "Invalid Rust value" };
    for (const input of [{ $tag: "Circle", _0: bad }, { ...shape, other: false },
      Object.create(shape), { $tag: bad }, { $tag: "Circle", _0: 2 ** 32 }])
      assert.throws(() => mod.perimeter(input), invalid);
    assert.throws(() => mod.event(0, 0, 0, bad), { name: "TypeError", message: "Expected a Rust bool" });
    assert.throws(() => mod.score({ $tag: "Draw", _0: shape, _1: bad }), invalid);
  }
  return rows;
}
