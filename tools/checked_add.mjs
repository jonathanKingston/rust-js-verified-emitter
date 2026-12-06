import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";

const { checked_add } = await import(pathToFileURL(process.argv[2]));

assert.equal(checked_add(9, 4), 13);
assert.equal(checked_add(0, 1), 1);
assert.equal(checked_add(0xfffffffe, 1), 0xffffffff);
assert.throws(() => checked_add(0xffffffff, 1), /^Error: Rust panic$/);
console.log("Extracted LLBC addition emitted and ran as checked u32 addition.");
