// Source-backed differential assertion adapter. This handwritten test driver is
// separate from compiler output. Optional Wasm is a genuine Rust wasm32 control.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import {pathToFileURL} from 'node:url';
import {checkLlbcUnsigned} from './llbc_unsigned_assertions.mjs';
const [modulePath, profileText, wasmPath] = process.argv.slice(2);
const bits = Number(profileText);
assert.ok(bits === 32 || bits === 64);
const m = await import(pathToFileURL(modulePath));
const wasm = wasmPath ? (await WebAssembly.instantiate(fs.readFileSync(wasmPath), {})).instance.exports : null;
const normalize = value => {
  if (typeof value === 'number' || typeof value === 'bigint') return String(value);
  if (typeof value === 'boolean') return value;
  return Object.fromEntries(Object.entries(value).map(([key, field]) => [key, normalize(field)]));
};
const argument = (kind, text) => {
  if (kind === 'bool') return text === 'true';
  const n = BigInt(text);
  return kind === 'usize' && bits === 64 && n > 9007199254740991n ? n : Number(n);
};
let input = '';
for await (const chunk of process.stdin) input += chunk;
let count = 0;
for (const row of JSON.parse(input)) {
  const args = row.args.map((value, index) => argument(row.kinds[index], value));
  const actual = m[row.name](...args);
  assert.deepEqual(normalize(actual), row.expected, row.name + '(' + row.args + ')');
  if (wasm) {
    const controlArgs = row.args.map((text, index) => row.kinds[index] === 'bool' ? text === 'true' : Number(text));
    const control = row.name === 'snapshot' ? {
      byte: wasm.snapshot_byte(...controlArgs) >>> 0,
      size: wasm.snapshot_size(...controlArgs) >>> 0,
      low: wasm.snapshot_low(...controlArgs) >>> 0,
    } : typeof actual === 'boolean' ? !!wasm[row.name](...controlArgs) : wasm[row.name](...controlArgs) >>> 0;
    assert.deepEqual(normalize(control), row.expected, 'genuine wasm32 control ' + row.name);
  }
  count++;
}
checkLlbcUnsigned(m, bits);
console.log(JSON.stringify({profile: bits, sourceCases: count, control: wasm ? 'genuine Rust wasm32' : 'native host Rust'}));
