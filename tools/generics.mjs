import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const unsigned = [0, 1, 7, 0x7fffffff, 0x80000000, 0xffffffff];
const small = [0, 1, 3];
const ints = [0, -1, 0x7fffffff, -0x80000000];
const cases = [["sides_total"]];

for (const first of [true, false]) {
  for (const left of unsigned) for (const right of [0, 0xffffffff]) cases.push(["pick_u32", first, left, right]);
  for (const left of [true, false]) for (const right of [true, false]) cases.push(["pick_bool", first, left, right]);
  for (const left of ints) cases.push(["pick_i32", first, left, -7]);
  for (const side of unsigned) for (const width of unsigned) cases.push(["chosen_total", first, side, width]);
}
for (const side of unsigned) {
  cases.push(["square_total", side]);
  for (const width of unsigned) {
    cases.push(["rect_total", side, width], ["scores", side, width]);
    for (const height of [0, 1, 0xffffffff]) cases.push(["mixed", side, width, height]);
  }
  for (const times of small) cases.push(["repeated", side, times]);
}
cases.push(["repeated", 1, 2000]);
for (const left of unsigned) for (const right of [0, 0xffffffff]) cases.push(["swapped_left", left, right]);
for (const left of [true, false]) for (const right of [true, false]) cases.push(["swapped_flag", left, right]);
for (const left of ints) for (const right of ints) cases.push(["make_pair", left, right]);
for (const value of unsigned) for (const flag of [true, false]) cases.push(["tiles", value, flag]);

const lines = cases.map(case_ => case_.map(String).join(" "));
const expected = execFileSync(native, { encoding: "utf8", input: lines.join("\n") + "\n" })
  .trim().split("\n");
assert.equal(expected.length, cases.length);
for (const [index, [name, ...args]] of cases.entries()) {
  if (expected[index] === "panic") {
    assert.throws(() => js[name](...args), /^Error: Rust panic$/, lines[index]);
  } else {
    const got = js[name](...args);
    assert.equal(name === "make_pair" ? `${got.left},${got.right}` : String(got), expected[index], lines[index]);
  }
}

// Instances are private: only the monomorphic wrappers are exported.
assert.deepEqual(Object.keys(js).sort(), ["chosen_total", "make_pair", "mixed", "pick_bool",
  "pick_i32", "pick_u32", "rect_total", "repeated", "scores", "sides_total", "square_total",
  "swapped_flag", "swapped_left", "tiles"]);
assert.throws(() => js.pick_u32(1, 0, 0), TypeError);
assert.throws(() => js.pick_i32(true, 0.5, 0), RangeError);
// One instance per (function, arguments): pick is reached at u32 (twice), bool and i32.
const source = readFileSync(emitted, "utf8");
assert.equal((source.match(/^function \$f\d+\(v1, v2, v3\) \{\n  let v0, v4;/gm) ?? []).length, 3);
console.log(`Rust and JavaScript agree on ${cases.length} generic and trait cases.`);
