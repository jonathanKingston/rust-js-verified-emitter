import assert from 'node:assert/strict';

// Use the original runtime's query as an observable stop at the start of DOM
// rendering. The failure is intentional; completed DOM histories live in the
// separate browser gate attached to the leading evidence.
export function replay(apply) {
  const stringify = JSON.stringify;
  const globals = Object.fromEntries(['document', 'localStorage'].map(key =>
    [key, Object.getOwnPropertyDescriptor(globalThis, key)]));
  try {
    const report = [];
    for (const name of ['skip', 'save', 'platform write fails', 'source snapshot read fails',
      'snapshot argument guard fails', 'render model read fails', 'render editing read fails']) {
      const queryError = new Error('stop at first checked query');
      const snapshotError = new Error('source snapshot read failed');
      const writeError = new Error('platform storage did not allow write');
      const lateReadError = new Error('post-write accessor failed');
      const trace = [];
      const savedRows = [
        { id: 1, done: false, title: 'first\u0000é🦀' },
        { id: 4294967295, done: true, title: '' },
      ];
      if (name === 'source snapshot read fails') {
        Object.defineProperty(savedRows[0], 'title', { get() { throw snapshotError; } });
      }
      if (name === 'snapshot argument guard fails') savedRows[0].done = 1;
      const original = { tasks: savedRows, next_id: 4294967295, filter: 0 };
      const replacement = { get tasks() { trace.push('fresh model tasks'); return []; }, filter: 1 };
      let live = original;
      let editing = null;
      let payload;
      const app = {
        get model() {
          trace.push(live === original ? 'original model' : 'fresh model');
          if (name === 'render model read fails' && live === replacement) throw lateReadError;
          return live;
        },
        get editing() {
          trace.push('editing');
          if (name === 'render editing read fails') throw lateReadError;
          assert.equal(editing, name === 'skip' ? null : 41);
          return editing;
        },
        set model(_) { assert.fail('write-back to public App model'); },
        set editing(_) { assert.fail('write-back to public App editing'); },
        get listeners() { assert.fail('unused App listeners'); },
      };
      globalThis.document = { querySelector(selector) { trace.push('query ' + selector); throw queryError; } };
      globalThis.localStorage = { setItem(key, bytes) {
        trace.push(['storage', key, bytes]);
        live = replacement;
        editing = 41;
        if (name === 'platform write fails') throw writeError;
      } };
      JSON.stringify = value => { payload = value; return stringify(value); };
      let error;
      try { apply(app, name !== 'skip'); } catch (caught) { error = caught; }
      JSON.stringify = stringify;
      const saved = { version: 1, next_id: 4294967295,
        tasks: [{ id: 1, completed: false, title: 'first\u0000é🦀' }, { id: 4294967295, completed: true, title: '' }] };
      const attempted = ['storage', 'todos-rust-llbc', stringify(saved)];
      if (name === 'skip') {
        assert.equal(error, queryError);
        assert.deepEqual(trace, ['original model', 'editing', 'query #main']);
      } else if (name === 'source snapshot read fails') {
        assert.equal(error, snapshotError);
        assert.deepEqual(trace, ['original model']);
      } else if (name === 'snapshot argument guard fails') {
        assert(error instanceof TypeError);
        assert.equal(error.message, 'Invalid DOM boundary value: expected bool');
        assert.deepEqual(trace, ['original model']);
      } else {
        assert.deepEqual(payload, saved);
        assert.notEqual(payload, original);
        assert.notEqual(payload.tasks, savedRows);
        for (const [index, row] of payload.tasks.entries()) assert.notEqual(row, savedRows[index]);
        if (name === 'render model read fails' || name === 'render editing read fails') {
          assert.equal(error, lateReadError);
          assert.deepEqual(trace, ['original model', attempted, 'fresh model',
            ...(name === 'render editing read fails' ? ['editing'] : [])]);
        } else {
          assert.equal(error, queryError);
          assert.deepEqual(trace, ['original model', attempted, 'fresh model', 'editing', 'fresh model tasks', 'query #main']);
        }
      }
      if (trace.every(step => !Array.isArray(step))) assert.equal(payload, undefined);
      assert.equal(Object.isFrozen(app), false);
      report.push({ name, trace });
    }
    return report;
  } finally {
    JSON.stringify = stringify;
    for (const [name, descriptor] of Object.entries(globals)) {
      if (descriptor) Object.defineProperty(globalThis, name, descriptor);
      else delete globalThis[name];
    }
  }
}
