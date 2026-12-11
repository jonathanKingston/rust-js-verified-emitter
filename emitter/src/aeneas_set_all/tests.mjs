import assert from 'node:assert/strict';

let source = '';
for await (const chunk of process.stdin) source += chunk;
const { run } = await import('data:text/javascript,' + encodeURIComponent(source));
const failure = new Error('late indexed getter');
const trace = [];
let done = false;
const row = {
  get done() { trace.push('read row'); return done; },
  set done(value) { trace.push('write row'); done = value; },
};
const vectors = [[], [row], [row], Array(2), Array(2)];
Object.defineProperty(vectors[4], 1, { get() { trace.push('late getter'); throw failure; } });
let capture = 0;
const model = {
  next_id: 2,
  filter: 0,
  get tasks() { trace.push('capture ' + capture); return vectors[capture++]; },
  set tasks(_) { assert.fail('would replace caller vector'); },
};
assert.throws(() => run(model), error => error === failure);
assert.equal(done, true);
assert.deepEqual(trace, ['capture 0', 'capture 1', 'capture 2', 'read row', 'write row', 'capture 3', 'capture 4', 'late getter']);
