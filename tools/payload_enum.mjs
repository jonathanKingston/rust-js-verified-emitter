import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const numbers = [0, 1, 7, 0xfffffffe, 0xffffffff];
const kinds = [0, 1, 2];
const shapes = [];
for (const kind of kinds) for (const a of numbers) for (const b of [0, 7, 0xffffffff]) shapes.push([kind, a, b]);
const cases = [];
for (const shape of shapes) {
  cases.push(["shape", ...shape], ["perimeter", ...shape], ["reshape", ...shape]);
}
for (const x of shapes.filter((_, index) => index % 3 === 0)) {
  for (const y of shapes.filter((_, index) => index % 4 === 0)) cases.push(["pair", ...x, ...y]);
}
for (const kind of [0, 1, 2]) {
  for (const a of [0, 1, 2, 3]) {
    for (const b of [0, 1, 7, 0xffffffff]) {
      for (const flag of [false, true]) cases.push(["event", kind, a, b, flag], ["score", kind, a, b, flag]);
    }
  }
}
for (const id of [0, 3, 0xffffffff]) {
  for (const kind of kinds) for (const a of [0, 5, 0xffffffff]) cases.push(["tag", id, kind, a], ["tagged_size", id, kind, a]);
}

// Enum inputs come from the emitted constructors, so they cross the public
// boundary as the values the lowering itself produces.
const call = (name, args) => {
  switch (name) {
    case "perimeter":
    case "reshape":
      return js[name](js.shape(...args));
    case "pair":
      return js.pair(js.shape(...args.slice(0, 3)), js.shape(...args.slice(3)));
    case "score":
      return js.score(js.event(...args));
    default:
      return js[name](...args);
  }
};

const lines = cases.map(entry => entry.join(" "));
const expected = execFileSync(native, { encoding: "utf8", input: lines.join("\n") + "\n" })
  .trim().split("\n");
assert.equal(expected.length, cases.length);
for (const [index, [name, ...args]] of cases.entries()) {
  if (expected[index] === "panic") {
    assert.throws(() => call(name, args), /^Error: Rust panic$/, lines[index]);
    continue;
  }
  assert.deepStrictEqual(call(name, args), JSON.parse(expected[index]), lines[index]);
}

// The public guards accept exactly the lowered layout.
const rejected = [
  null, 1, "Circle", [], {}, { $tag: "Square" }, { $tag: "Circle" }, { $tag: "Circle", _0: -1 },
  { $tag: "Circle", _0: 1.5 }, { $tag: "Circle", _0: "1" }, { $tag: "Circle", _0: 1, extra: 0 },
  { $tag: "Rect", w: 1 }, { $tag: "Empty", _0: 1 }, Object.create({ $tag: "Empty" }),
];
for (const value of rejected) {
  assert.throws(() => js.perimeter(value), TypeError, JSON.stringify(value));
}
assert.equal(js.perimeter({ h: 2, w: 3, $tag: "Rect" }), 5);
assert.throws(() => js.score({ $tag: "Draw", _0: { $tag: "Oval" }, _1: true }), TypeError);
assert.throws(() => js.score({ $tag: "Signal", light: "Red", after: 1 }), TypeError);
assert.equal(js.score({ $tag: "Signal", light: { $tag: "Green" }, after: 9 }), 9);
console.log(`Rust and JavaScript agree on ${cases.length} payload enum cases.`);
