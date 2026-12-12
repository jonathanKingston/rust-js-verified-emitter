import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { checkGuardOrder } from "./guard_order_cases.mjs";
const [native, ...files] = process.argv.slice(2);
const expected = execFileSync(native, {encoding: "utf8"}).trim().split("\n");
for (const file of files) {
  await checkGuardOrder(file, expected);
  assert.match(readFileSync(file, "utf8"), /while \(true\)/,
    "effectful guard must retain its ordered prefix");
}
console.log(`Guard order, cross-slice bounds and overflow agree on ${expected.length} native cases.`);
