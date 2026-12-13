import assert from "node:assert/strict";
import test from "node:test";
import { scannerConsistency } from "./consistency.mjs";

test("a stable per-page scanner must also agree across variants and tabs", () => {
  const check = scannerConsistency();
  check("default", 31495);
  check("shared", 31495);
  assert.throws(() => check("shared", 31511), /default=31495, shared=31511/);
  assert.throws(() => check("default", 0), /mismatch/);
});

test("missing or malformed counts cannot establish a baseline", () => {
  for (const count of [undefined, null, "31495", -1, NaN, 1.5]) {
    assert.throws(() => scannerConsistency()("bad", count), /Invalid/);
  }
});
