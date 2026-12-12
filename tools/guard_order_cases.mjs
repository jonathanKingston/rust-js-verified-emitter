import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";

export async function checkGuardOrder(file, expected) {
  const {guard_order, comparison_order, false_only, other_slice} = await import(pathToFileURL(file));
  const results = [];
  const run = action => {
    try { results.push(String(action())); }
    catch (error) {
      assert.match(String(error), /^Error: Rust panic$/);
      results.push("panic");
    }
  };
  for (const bytes of [[], [10], [35], [10, 35, 10]]) {
    for (const ticks of [0, 0xfffffffc, 0xfffffffe, 0xffffffff]) {
      run(() => guard_order(Uint8Array.from(bytes), ticks));
    }
  }
  for (const value of [0, 1, 0xfffffffe, 0xffffffff]) run(() => comparison_order(value));
  for (const value of [0, 1, 0xfffffffe, 0xffffffff]) run(() => false_only(value));
  for (const other of [[], [0], [10]]) {
    run(() => other_slice(Uint8Array.of(0, 0), Uint8Array.from(other)));
  }
  assert.deepEqual(results, expected);
}
