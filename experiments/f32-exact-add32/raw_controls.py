"""Run raw-number conformance probes in a disposable generated-module directory."""
import os
import subprocess

PROBES = r"""import assert from 'node:assert/strict';

const variants = ['unrounded', 'wrong-guard', 'duplicate-guard', 'operand', 'reference', 'shadow'];
const actual = (await import('./exact-add32.mjs')).add32;
const available = {};
for (const key of variants) available[key] = (await import(`./${key}.mjs`)).add32;
const midpoint = 2 ** -24;
const buf = new ArrayBuffer(8);
const view = new DataView(buf);
function bits(n) { view.setFloat64(0,n); return view.getBigUint64(0); }
assert.equal(bits(actual(1, midpoint)), 0x3ff0000000000000n);
assert.equal(bits(available.unrounded(1, midpoint)), 0x3ff0000010000000n);
assert(Object.is(actual(-0, -0), -0));
assert(Object.is(actual(1, -1), +0));
assert(Number.isNaN(actual(NaN, 1)));
assert(Number.isNaN(actual(Infinity, -Infinity)));
assert.throws(() => actual('1', 0), TypeError);
assert.throws(() => actual(1.1, 0), TypeError);
assert.doesNotThrow(() => available['wrong-guard'](1.1, 0));
assert.doesNotThrow(() => available['duplicate-guard'](1, 1.1));
assert.notEqual(actual(1,2), available.operand(1,2));
assert.notEqual(actual(1,2), available.reference(1,2));
assert.notEqual(actual(1,midpoint), available.shadow(1,midpoint));
console.log('exact raw midpoint', actual(1,midpoint), 'unrounded raw midpoint', available.unrounded(1,midpoint));
console.log('guards, wrong operands/return reference, module-local shadow, signed zeros and NaN controls verified');
"""

if __name__ == "__main__":
    subprocess.run(
        [os.environ.get("NODE", "node"), "--input-type=module", "-"],
        input=PROBES, text=True, check=True
    )
