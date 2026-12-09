// Bounded results: RESULTS.md. This harness performs no extraction or compilation.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {pathToFileURL} from 'node:url';

const [native, beforePath, afterPath] = process.argv.slice(2);
if (!native || !beforePath || !afterPath || process.argv.length !== 5) {
  throw new Error('usage: node checks.mjs NATIVE WRITE_BEFORE.mjs WRITE_AFTER.mjs');
}
const modules = {
  write_before: await import(pathToFileURL(beforePath).href),
  write_after: await import(pathToFileURL(afterPath).href),
};
for (const root of Object.keys(modules)) assert.equal(typeof modules[root][root], 'function');
const requests = Object.keys(modules).flatMap(root => [0, 4, 0xfffffffe, 0xffffffff].map(second => [root, 31, second]));
const rows = execFileSync(native, [], {
  input: requests.map(row => row.join(' ')).join('\n') + '\n',
  encoding: 'utf8', timeout: 10000,
}).trim().split('\n').map(JSON.parse);
assert.equal(rows.length, requests.length);
const observed = new Map();
for (const [index, [root, left, secondLeft]] of requests.entries()) {
  const first = {left, right: 19};
  const second = {left: secondLeft, right: 29};
  assert.notEqual(first, second); // No invalid native mutable aliases.
  let outcome;
  try {
    outcome = {outcome: 'ok', result: modules[root][root](first, second)};
  } catch (error) {
    assert.equal(error.constructor, Error);
    assert.equal(error.message, 'Rust panic');
    outcome = {outcome: 'panic', result: null};
  }
  const actual = {...outcome, first, second};
  assert.deepEqual(actual, rows[index], requests[index].join(' '));
  observed.set(`${root}:${secondLeft}`, actual);
}
for (const second of [0, 4, 0xfffffffe]) {
  assert.deepEqual(observed.get(`write_before:${second}`), observed.get(`write_after:${second}`));
}
const before = observed.get('write_before:4294967295');
const after = observed.get('write_after:4294967295');
assert.equal(before.outcome, 'panic');
assert.equal(after.outcome, 'panic');
assert.equal(before.first.left, 7);
assert.equal(after.first.left, 31);
console.log('8 distinct-object native/legacy observations matched; equal success states and different first.left after second overflow.');
console.log(JSON.stringify({overflow: {write_before: before, write_after: after}}));
