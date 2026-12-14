import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const values = [0, 1, 2, 127, 128, 255, 256, 257, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff];
const cases = [];

for (const name of ["le_u32", "ge_u32", "le_u8", "lt_u8", "ge_usize", "gt_usize"]) {
  for (const left of values) for (const right of values) cases.push([name, left, right]);
}
for (const value of [true, false]) cases.push(["not", value]);
for (const value of values) {
  for (const low of values) {
    for (const high of [0, 1, 255, 0xffffffff]) {
      cases.push(["outside", value, low, high], ["clamp", value, low, high]);
    }
  }
}

const lines = cases.map(case_ => case_.join(" "));
const expected = execFileSync(native, {
  encoding: "utf8",
  input: lines.join("\n") + "\n",
}).trim().split("\n");
assert.equal(expected.length, cases.length);

for (const [index, [name, ...args]] of cases.entries()) {
  if (expected[index] === "panic") {
    assert.throws(() => js[name](...args), /^Error: Rust panic$/, lines[index]);
    continue;
  }
  const got = js[name](...args);
  assert.ok(Object.is(got, JSON.parse(expected[index])),
    `${lines[index]}: expected ${expected[index]}, got ${got}`);
}
// A JS non-boolean must not reach `!`.
assert.throws(() => js.not(0), /TypeError/);
console.log(`Rust and JavaScript agree on ${cases.length} ordering and negation cases.`);
