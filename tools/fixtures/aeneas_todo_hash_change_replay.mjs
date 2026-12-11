// Replay the exact public LLBC outputs through their real checked host until the first render query.
import assert from 'node:assert/strict';

const route = ['clear', 'model:1', 'hash'];
const render = ['model:2', 'editing', 'filter:old', 'query:#main'];
const cases = [
  ['active', '#/active', [...route, 'write:old:1', ...render], 1],
  ['completed', '#/completed', [...route, 'write:old:2', ...render], 2],
  ['fallback', '#/other', [...route, 'write:old:0', ...render], 0],
  ['replace', '#/active', [...route, 'replace', 'write:old:1',
    'model:2', 'editing', 'filter:new', 'query:#main'], 1],
  ['clear', '#/active', ['clear'], 2],
  ['capture', '#/active', route.slice(0, 2), 2],
  ['hash', '#/active', route, 2],
  ['invalid-text', '\ud800', route, 2],
  ['store', '#/active', [...route, 'write:old:1'], 1],
  ['later-model', '#/active', [...route, 'write:old:1', 'model:2'], 1],
  ['later-editing', '#/active', [...route, 'write:old:1', 'model:2', 'editing'], 1],
];

function replay(onEvent, name, hash) {
  const events = [];
  const sentinel = new Error('first deliberate failure');
  const listeners = [];
  let editing = { value: 42 };
  let started = false;
  let modelReads = 0;
  const filters = { old: 2, new: 0 };
  function model(label) {
    return {
      tasks: [], next_id: 17,
      get filter() {
        if (started) events.push('filter:' + label);
        return filters[label];
      },
      set filter(value) {
        events.push('write:' + label + ':' + value);
        filters[label] = value;
        if (name === 'store') throw sentinel;
      },
    };
  }
  const oldModel = model('old');
  const replacement = model('new');
  let selected = oldModel;
  const app = {
    listeners,
    get model() {
      if (started) {
        events.push('model:' + ++modelReads);
        if ((name === 'capture' && modelReads === 1) || (name === 'later-model' && modelReads === 2)) {
          throw sentinel;
        }
      }
      return selected;
    },
    get editing() {
      if (started) {
        events.push('editing');
        if (name === 'later-editing') throw sentinel;
      }
      return editing;
    },
    set editing(value) {
      started = true;
      events.push('clear');
      assert.equal(value, null);
      if (name === 'clear') throw sentinel;
      editing = value;
    },
  };
  // Boundary validation can read the values before the first branch store. Record only
  // effects after that store starts. Use the actual checked DOM imports in both modules.
  const globals = {
    window: { location: {
      get hash() {
        events.push('hash');
        if (name === 'hash') throw sentinel;
        if (name === 'replace') {
          events.push('replace');
          selected = replacement;
        }
        return hash;
      },
    } },
    document: {
      querySelector(selector) {
        events.push('query:' + selector);
        throw sentinel;
      },
    },
    localStorage: {
      setItem() {
        events.push('unexpected storage write');
        throw new Error('HashChange must never save');
      },
    },
  };
  const previous = Object.keys(globals).map(key => [key, Object.getOwnPropertyDescriptor(globalThis, key)]);
  try {
    for (const [key, value] of Object.entries(globals)) {
      Object.defineProperty(globalThis, key, { value, configurable: true });
    }
    assert.throws(() => onEvent(app, 6, 7), name === 'invalid-text'
      ? { name: 'TypeError', message: 'Invalid DOM boundary value: expected text' }
      : error => error === sentinel);
    assert.equal(app.listeners, listeners);
    assert.equal(listeners.length, 0);
    assert.equal(oldModel.next_id, 17);
    assert.equal(replacement.next_id, 17);
    return { events, editing, filters, replacementSelected: selected === replacement };
  } finally {
    for (const [key, descriptor] of previous) {
      if (descriptor) Object.defineProperty(globalThis, key, descriptor);
      else delete globalThis[key];
    }
  }
}

export function compareHashChange(legacy, shared) {
  return cases.map(([name, hash, events, old]) => {
    const expected = {
      events, editing: name === 'clear' ? { value: 42 } : null,
      filters: { old, new: 0 }, replacementSelected: name === 'replace',
    };
    const legacyResult = replay(legacy, name, hash);
    assert.deepEqual(legacyResult, expected, 'legacy ' + name);
    const sharedResult = replay(shared, name, hash);
    assert.deepEqual(sharedResult, legacyResult, 'shared ' + name);
    return { name, ...sharedResult };
  });
}
