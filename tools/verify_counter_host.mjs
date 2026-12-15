// Exercise the actual npm formatter and browser adapter. Getter and setter
// throws target the real module boundary, without rewriting either module.
import assert from 'node:assert/strict';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const [directory] = process.argv.slice(2);
const load = tag => import(pathToFileURL(join(directory, 'host.' + tag + '.mjs')));
const [legacy, shared, single] = await Promise.all(['old','whole','root-render'].map(load));
const fail = Object.freeze({ reason: 'unchanged host exception' });
let touches = 0;
const poison = { [Symbol.toPrimitive]() { touches++; return 1; } };

function exercise(api) {
  const trace = [];
  let mode = 'ordinary';
  globalThis.document = {
    getElementById(id) {
      trace.push(['lookup', id]);
      if (mode === 'lookup') throw fail;
      if (mode === 'missing') return null;
      return {
        set textContent(value) {
          trace.push(['write', value]);
          if (mode === 'write') throw fail;
        }
      };
    }
  };
  try {
    for (const value of [0, -0, 1, 10, 65536, 0x80000000, 0xffffffff]) {
      assert.equal(api.render(value), undefined);
      assert.deepEqual(trace.slice(-2), [['lookup', 'count'], ['write', String(value)]]);
    }
    for (const value of [undefined, null, false, '3', 1n, NaN, Infinity, -1, 1.5, 0x100000000, poison]) {
      assert.throws(() => api.render(value), RangeError);
    }
    assert.equal(trace.length, 14);
    for (mode of ['lookup', 'write', 'missing']) {
      const start = trace.length;
      if (mode === 'missing') assert.throws(() => api.render(3), /^Error: Missing element #count$/);
      else assert.throws(() => api.render(3), e => e === fail);
      assert.deepEqual(trace.slice(start), mode === 'write'
        ? [['lookup', 'count'], ['write', '3']] : [['lookup', 'count']]);
    }
    mode = 'ordinary';
    api.render(4);
    return trace;
  } finally {
    delete globalThis.document;
  }
}
const baseline = exercise(legacy);
assert.deepEqual(exercise(shared), baseline);
assert.deepEqual(exercise(single), baseline);
for (const api of [legacy, shared]) {
  assert.equal(api.panic_if_requested(false), 7);
  assert.throws(() => api.panic_if_requested(true), /^Error: Rust panic$/);
  assert.throws(() => api.panic_if_requested(poison), TypeError);
  for (const index of [-0, 0, 1]) assert.equal(api.indexed_value(index), index === 1 ? 11 : 7);
  for (const index of [2, 3, 0x80000000, 0xffffffff]) {
    assert.throws(() => api.indexed_value(index), /^Error: Rust panic$/);
  }
  for (const index of [-1, 0x100000000, NaN, 1n, poison]) assert.throws(() => api.indexed_value(index), RangeError);
}
assert.equal(touches, 0);
console.log('Browser host differential passed npm formatting, pre-call guards, host throws and both panic paths.');
