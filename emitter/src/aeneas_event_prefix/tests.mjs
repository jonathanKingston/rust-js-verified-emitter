import assert from 'node:assert/strict';

let source = '';
for await (const chunk of process.stdin) source += chunk;
const { run } = await import('data:text/javascript,' + encodeURIComponent(source));
const trace = [];
const fail = new Error('selected arm failure');
globalThis.probe = (tag, raw) => {
  trace.push([tag, raw]);
  if (raw === 37) throw fail;
};
const model = Object.freeze({ next_id: 0, filter: 0, tasks: Object.freeze([]) });
const app = Object.freeze({ model, editing: null, listeners: Object.freeze([]) });
for (const unknown of [7, 2147483648, 4294967295]) assert.equal(run(app, unknown, 37), undefined);
assert.throws(() => run(app, -1, 0));
assert.throws(() => run(app, 0, -1));
assert.deepEqual(trace, []);
for (const tag of [6, 5, 4, 3, 2, 1, 0]) assert.equal(run(app, tag, 4294967295), undefined);
assert.throws(() => run(app, 4, 37), error => error === fail);
assert.deepEqual(trace, [6, 5, 4, 3, 2, 1, 0].map(tag => [tag, 4294967295]).concat([[4, 37]]));
assert.equal(app.model, model);
