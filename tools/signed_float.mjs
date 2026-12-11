import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const ints = [0, 1, -1, 2, -3, 7, 46341, -46341, 0x7fffffff, -0x80000000];
const unsigned = [0, 1, 0x7fffffff, 0x80000000, 0xffffffff];
const floats = [0, -0, 0.1, -2.5, 1e300, -1e-300, 4294967295.5, 2147483647.9, -2147483648.9,
  Infinity, -Infinity, NaN];
const cases = [];

for (const name of ["add_i32", "sub_i32", "mul_i32", "div_i32", "rem_i32", "less_i32",
  "at_most_i32", "equal_i32"]) {
  for (const left of ints) for (const right of ints) cases.push([name, left, right]);
}
for (const name of ["add_f64", "sub_f64", "mul_f64", "div_f64", "rem_f64", "less_f64",
  "at_least_f64", "equal_f64", "different_f64"]) {
  for (const left of floats) for (const right of floats) cases.push([name, left, right]);
}
for (const value of ints) {
  for (const name of ["neg_i32", "offset", "sign", "i32_to_f64", "i32_to_u32"]) cases.push([name, value]);
}
for (const value of [...floats, -5, 5, 3.99, -3.99]) {
  for (const name of ["neg_f64", "scale", "f64_to_i32", "f64_to_u32"]) cases.push([name, value]);
}
for (const value of unsigned) cases.push(["u32_to_f64", value], ["u32_to_i32", value]);
for (const x of [0, -2.5, 1e300]) {
  for (const y of [0.5, -Infinity]) {
    for (const row of [0, -4, 0x7fffffff]) cases.push(["midpoint", x, y, row]);
  }
}
for (const x of [0, -2.5, NaN]) {
  for (const row of [0, -4, 0x40000000]) cases.push(["make_point", x, row]);
}

const encode = value => Object.is(value, -0) ? "-0" : String(value);
const decode = value => value === "NaN" ? NaN : value === "Infinity" ? Infinity
  : value === "-Infinity" ? -Infinity : value === "-0" ? -0 : value;
const revive = value => Array.isArray(value) ? value.map(decode) : decode(value);
const lines = cases.map(([name, ...args]) => [name, ...args.map(encode)].join(" "));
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
  const want = revive(JSON.parse(expected[index]));
  let got = js[name](...args);
  if (name === "make_point") got = [got.x, got.y, got.row];
  // Object.is tells -0 from 0 and matches NaN, so f64 results compare bit-exactly
  // (JavaScript has a single NaN value).
  assert.ok(Array.isArray(want)
    ? want.length === got.length && want.every((value, i) => Object.is(value, got[i]))
    : Object.is(got, want), `${lines[index]}: expected ${expected[index]}, got ${got}`);
}

for (const [name, bad] of [["add_i32", 0.5], ["add_i32", -0], ["add_i32", 0x80000000],
  ["add_i32", "1"], ["add_f64", "1"], ["add_f64", 1n]]) {
  assert.throws(() => js[name](bad, 0), name === "add_f64" ? TypeError : RangeError, `${name}(${String(bad)})`);
}
console.log(`Rust and JavaScript agree on ${cases.length} i32 and f64 cases.`);
