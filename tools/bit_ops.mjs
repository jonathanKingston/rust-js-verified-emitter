import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const unsigned = [0, 1, 2, 3, 7, 0xff, 0xffff, 65536, 65537, 0x7fffffff, 0x80000000, 0xfffffffe,
  0xffffffff];
const ints = [0, 1, -1, 2, -3, 7, 0xffff, -65536, 0x7fffffff, -0x80000000];
const amounts = [0, 1, 15, 16, 31, 32, 33, 0xffffffff];
const signedAmounts = [0, 1, 31, 32, -1, -0x80000000];
const cases = [];

for (const name of ["mul_u32", "div_u32", "rem_u32", "and_u32", "or_u32", "xor_u32", "pack"]) {
  for (const left of unsigned) for (const right of unsigned) cases.push([name, left, right]);
}
for (const name of ["and_i32", "or_i32", "xor_i32"]) {
  for (const left of ints) for (const right of ints) cases.push([name, left, right]);
}
for (const value of unsigned) {
  for (const name of ["not_u32", "low_byte", "even"]) cases.push([name, value]);
  for (const amount of amounts) cases.push(["shl_u32", value, amount], ["shr_u32", value, amount]);
  for (const amount of signedAmounts) cases.push(["shr_by_i32", value, amount]);
}
for (const value of ints) {
  cases.push(["not_i32", value]);
  for (const amount of amounts) cases.push(["shl_i32", value, amount], ["shr_i32", value, amount]);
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
  // Object.is also rejects a -0 result, which no Rust integer has.
  assert.ok(Object.is(got, JSON.parse(expected[index])),
    `${lines[index]}: expected ${expected[index]}, got ${got}`);
}
console.log(`Rust and JavaScript agree on ${cases.length} remainder, bitwise and shift cases.`);
