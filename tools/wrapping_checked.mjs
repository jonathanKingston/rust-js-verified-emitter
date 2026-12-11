import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const unsigned = [0, 1, 2, 3, 0xffff, 65536, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff];
const ints = [0, 1, -1, 2, -3, 46341, -46341, 0x7fffffff, -0x80000000];
const amounts = [0, 1, 31, 32, 33, 0xffffffff];
const cases = [];

for (const op of ["add", "sub", "mul", "div", "rem"]) {
  for (const left of unsigned) for (const right of unsigned) {
    if (["add", "sub", "mul"].includes(op)) cases.push([`wrapping_${op}_u32`, left, right]);
    cases.push([`checked_${op}_u32`, left, right]);
  }
  for (const left of ints) for (const right of ints) {
    if (["add", "sub", "mul"].includes(op)) cases.push([`wrapping_${op}_i32`, left, right]);
    cases.push([`checked_${op}_i32`, left, right]);
  }
}
for (const value of unsigned) {
  cases.push(["wrapping_neg_u32", value]);
  for (const amount of amounts) cases.push(["wrapping_shl_u32", value, amount], ["wrapping_shr_u32", value, amount]);
}
for (const value of ints) {
  cases.push(["wrapping_neg_i32", value], ["checked_neg_i32", value]);
  for (const amount of amounts) cases.push(["wrapping_shl_i32", value, amount], ["wrapping_shr_i32", value, amount]);
}

const lines = cases.map(case_ => case_.join(" "));
const expected = execFileSync(native, {
  encoding: "utf8",
  input: lines.join("\n") + "\n",
}).trim().split("\n");
assert.equal(expected.length, cases.length);

for (const [index, [name, ...args]] of cases.entries()) {
  assert.notEqual(expected[index], "panic", `${lines[index]}: wrapping and checked methods never panic`);
  const got = js[name](...args);
  // Object.is also rejects a -0 result, which no Rust integer has.
  assert.ok(Object.is(got, JSON.parse(expected[index])),
    `${lines[index]}: expected ${expected[index]}, got ${got}`);
}
console.log(`Rust and JavaScript agree on ${cases.length} wrapping and checked cases.`);
