// Compare Rust's IEEE observations with the actual emitted module. NaN payloads
// and signs are deliberately not part of this scalar JavaScript interface.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
assert(native && emitted, "usage: node tools/float32.mjs NATIVE EMITTED");
const js = await import(pathToFileURL(emitted));
const bits = new DataView(new ArrayBuffer(8));
function f32(raw) {
  bits.setUint32(0, raw, true);
  return bits.getFloat32(0, true);
}
function f64(raw) {
  bits.setBigUint64(0, raw, true);
  return bits.getFloat64(0, true);
}
function f64Bits(value) {
  bits.setFloat64(0, value, true);
  return bits.getBigUint64(0, true);
}

const edge = [
  0, 0x80000000, 1, 0x80000001, 2, 3, 0x007fffff, 0x00800000,
  0x00800001, 0x3dcccccd, 0x3eaaaaab, 0x3f000000, 0x3f800000,
  0xbf800000, 0x3f800001, 0x4b800000, 0x7f7fffff, 0xff7fffff,
  0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000, 0x7f800001, 0x7fffffff,
];
const doubles = [
  0, -0, 0.1, 1 + 2 ** -24, 1 + 3 * 2 ** -24, 2 ** -150, -(2 ** -150),
  3 * 2 ** -150, 2 ** 128 - 2 ** 103, -(2 ** 128 - 2 ** 103),
  Infinity, -Infinity, NaN,
];
const rows = edge.length ** 2 + 150_000;
const input = Buffer.alloc(rows * 16);
let seed = 0x1094a012;
function randomWord() {
  seed ^= seed << 13;
  seed ^= seed >>> 17;
  seed ^= seed << 5;
  return seed >>> 0;
}
function setRow(i, left, right, wide) {
  input.writeUInt32LE(left, i * 16);
  input.writeUInt32LE(right, i * 16 + 4);
  input.writeBigUInt64LE(wide, i * 16 + 8);
}
let next = 0;
for (const left of edge) {
  for (const right of edge) {
    setRow(next, left, right, f64Bits(doubles[next % doubles.length]));
    next++;
  }
}
for (; next < rows; next++) {
  setRow(next, randomWord(), randomWord(),
    (BigInt(randomWord()) << 32n) | BigInt(randomWord()));
}

const expected = execFileSync(native, [], { input, maxBuffer: 12 * 1024 * 1024 });
assert.equal(expected.length, rows * 48);
let nan = 0;
let negativeZero = 0;
for (let i = 0; i < rows; i++) {
  const left = input.readUInt32LE(i * 16);
  const right = input.readUInt32LE(i * 16 + 4);
  const a = f32(left);
  const b = f32(right);
  const n = f64(input.readBigUInt64LE(i * 16 + 8));
  const answers = [
    js.copy(a), js.add(a, b), js.sub(a, b), js.mul(a, b), js.div(a, b),
    js.rem(a, b), js.neg(a), js.nonexact(a, b), js.literal(a), js.narrow(n),
  ];
  for (const [op, got] of answers.entries()) {
    const want = expected.readUInt32LE(i * 48 + op * 4);
    const same = Object.is(got, f32(want));
    if (!same) {
      assert.fail(`f32 op ${op} at row ${i}, operands ${left.toString(16)} ${right.toString(16)}: got ${got}, want ${f32(want)}`);
    }
    if (Number.isNaN(got)) nan++;
    if (want === 0x80000000) negativeZero++;
  }
  const want = expected.readBigUInt64LE(i * 48 + 40);
  const got = js.widen(a);
  assert(Object.is(got, f64(want)));
  if (Number.isNaN(got)) nan++;
  if (want === 0x8000000000000000n) negativeZero++;
}

for (const value of [0.1, 1 + 2 ** -24, 2 ** -150, 2 ** 128, "1", 1n, null, {}, new Number(1)]) {
  assert.throws(() => js.copy(value), TypeError);
}
assert(Object.is(js.copy(-0), -0));
assert.equal(js.nonexact(16_777_216, 1), 0); // Would be 1 without intermediate rounding.
assert.equal(js.narrow(0.1), Math.fround(0.1));
assert.throws(() => js.narrow("1"), TypeError);
console.log(`f32 parity: ${rows * 11} observations, ${nan} NaN-class, ${negativeZero} negative-zero exact; input SHA256 ${createHash("sha256").update(input).digest("hex")}`);
