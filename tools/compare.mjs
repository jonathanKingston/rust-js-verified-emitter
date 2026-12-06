import { strict as assert } from "node:assert";
import { execFileSync } from "node:child_process";
import { update, update_mut } from "../dist/counter.mjs";

const rows = execFileSync(process.argv[2], { encoding: "utf8" }).trim().split("\n");
for (const row of rows) {
  const [count, increment, expected, mutated] = row.split(" ");
  assert.equal(update(Number(count), increment === "true"), Number(expected), row);
  assert.equal(update_mut(Number(count), increment === "true"), Number(mutated), row);
  assert.equal(expected, mutated, row);
}
assert.equal(rows.length, 30);
console.log(`Native Rust and generated JavaScript agree on ${rows.length} transitions for both the free function and the mutable method.`);

for (const value of [-1, 1.5, 2 ** 32, NaN, "4"]) {
  assert.throws(() => update(value, true), RangeError);
}
assert.throws(() => update(4, 1), TypeError);
console.log("Generated JS rejects inputs outside the Rust scalar types.");
