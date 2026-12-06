import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const bools = [false, true];
const numbers = [0, 1, 0x7fffffff, 0x80000000, 0xffffffff];
const cases = [];

for (const [suffix, values] of [["bool", bools], ["u32", numbers]]) {
  for (const left of values) {
    for (const right of values) {
      cases.push([`equal_${suffix}`, left, right], [`different_${suffix}`, left, right]);
    }
  }
}
for (const operation of ["both", "either"]) {
  for (const left of bools) {
    for (const right of bools) {
      for (const trap of bools) {
        cases.push([operation, left, right, trap]);
      }
    }
  }
}
for (const mode of [0, 1, 2, 3, 7, 8, 0xfffffffe, 0xffffffff]) {
  for (const trap of bools) {
    cases.push(["classify", mode, trap]);
  }
}

const lines = cases.map(row => row.join(" "));
const expected = execFileSync(native, {
  encoding: "utf8",
  input: lines.join("\n") + "\n",
}).trim().split("\n");
assert.equal(expected.length, cases.length);

for (const [index, [name, ...args]] of cases.entries()) {
  if (expected[index] === "panic") {
    assert.throws(() => js[name](...args), /^Error: Rust panic$/, lines[index]);
  } else {
    assert.strictEqual(js[name](...args), JSON.parse(expected[index]), lines[index]);
  }
}
console.log(`Rust and JavaScript agree on ${cases.length} equality, short-circuit, and match cases.`);
