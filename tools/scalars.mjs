import assert from "node:assert/strict";
import { addU32, subU32, ltU32, gtU32 } from "../dist/scalar.mjs";

import { addU32 as addOnly } from "../dist/scalar-add.mjs";

const inputs = [0, 1, 10, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff];
const maximum = 0xffffffffn;
for (const x of inputs) {
  for (const y of inputs) {
    const left = BigInt(x);
    const right = BigInt(y);
    const sum = left + right;
    const difference = left - right;
    if (sum <= maximum) {
      assert.equal(addU32(x, y), Number(sum));
      assert.equal(addOnly(x, y), Number(sum));
    } else {
      assert.throws(() => addU32(x, y), /^Error: Rust panic$/);
      assert.throws(() => addOnly(x, y), /^Error: Rust panic$/);
    }
    if (difference >= 0n) {
      assert.equal(subU32(x, y), Number(difference));
    } else {
      assert.throws(() => subU32(x, y), /^Error: Rust panic$/);
    }
    assert.equal(ltU32(x, y), left < right);
    assert.equal(gtU32(x, y), left > right);
  }
}
console.log("Emitted scalar exports agree with exact BigInt at 49 operand pairs.");
