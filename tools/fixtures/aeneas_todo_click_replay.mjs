// Compare public roots through checked Event/Element handles. Stop before a
// clear/remove call mutates the model, or at the first query from apply(false).
import assert from 'node:assert/strict';

const clear = ['target', 'closest:.clear-completed'];
const destroy = [...clear, 'target', 'closest:.destroy'];
const row = [...destroy, 'target', 'closest:li[data-id]'];
const read = [...row, 'get:data-id'];
const apply = ['model:original', 'editing', 'query:#main'];
const cases = [
  ['unmatched', '42', destroy, 'ok'],
  ['target-error', '42', ['target'], 'sentinel'],
  ['clear-before-destroy', '42', [...clear, 'model:original'], 'sentinel'],
  ['clear-error', '42', clear, 'sentinel'],
  ['destroy-error', '42', destroy, 'sentinel'],
  ['row-error', '42', row, 'sentinel'],
  ['row-absent', '42', [...row, ...apply], 'sentinel'],
  ['attribute-error', '42', read, 'sentinel'],
  ['zero-id', '0', [...read, ...apply], 'sentinel'],
  ['attribute-absent', null, [...read, ...apply], 'sentinel'],
  ['invalid-id', 'not a number', read, 'u32'],
  ['wide-id', '4294967296', read, 'u32'],
  ['present-id', '42', [...read, 'model:original'], 'sentinel'],
  ['max-id', '4294967295', [...read, 'model:original'], 'sentinel'],
  ['replacement-model', '42', [...read, 'replace:model', 'model:replacement'], 'sentinel'],
];
const beforeMutation = new Set(['clear-before-destroy', 'present-id', 'max-id', 'replacement-model']);

function observe(checked, onEvent, name, attribute, exit) {
  const sentinel = new Error('first deliberate failure');
  const events = [];
  const original = { tasks: [], filter: 0, next_id: 43 };
  const replacement = { tasks: [], filter: 1, next_id: 44 };
  let selected = original;
  let started = false;
  let listener;
  const app = {
    listeners: [],
    get model() {
      if (started) {
        events.push('model:' + (selected === original ? 'original' : 'replacement'));
        if (beforeMutation.has(name)) throw sentinel;
      }
      return selected;
    },
    get editing() {
      if (started) events.push('editing');
      return null;
    },
  };
  class Element {
    closest(selector) {
      events.push('closest:' + selector);
      if (selector === '.clear-completed') {
        if (name === 'clear-error') throw sentinel;
        return name === 'clear-before-destroy' ? this : null;
      }
      if (selector === '.destroy') {
        if (name === 'destroy-error') throw sentinel;
        return name === 'unmatched' ? null : this;
      }
      assert.equal(selector, 'li[data-id]');
      if (name === 'row-error') throw sentinel;
      return name === 'row-absent' ? null : this;
    }
    getAttribute(attributeName) {
      events.push('get:' + attributeName);
      assert.equal(attributeName, 'data-id');
      if (name === 'attribute-error') throw sentinel;
      if (name === 'replacement-model') {
        selected = replacement;
        events.push('replace:model');
      }
      return attribute;
    }
  }
  const target = new Element();
  class Event {
    get target() {
      started = true;
      events.push('target');
      if (name === 'target-error') throw sentinel;
      return target;
    }
  }
  const globals = {
    Element, Event,
    window: {
      addEventListener(kind, callback) {
        assert.equal(kind, 'click');
        listener = callback;
      },
      removeEventListener(kind, callback) {
        assert.equal(kind, 'click');
        assert.equal(callback, listener);
        listener = undefined;
      },
    },
    document: {
      querySelector(selector) {
        events.push('query:' + selector);
        throw sentinel;
      },
    },
    localStorage: {
      setItem() {
        events.push('unexpected storage write');
      },
    },
  };
  const previous = Object.keys(globals).map(key => [key, Object.getOwnPropertyDescriptor(globalThis, key)]);
  try {
    for (const [label, value] of Object.entries(globals)) {
      Object.defineProperty(globalThis, label, { value, configurable: true });
    }
    const stop = checked.start(() => {
      checked.dom_listen(0, 'click', 2);
      return app;
    }, onEvent, () => {});
    try {
      const dispatch = () => listener(new Event());
      if (exit === 'ok') assert.equal(dispatch(), undefined);
      else if (exit === 'sentinel') assert.throws(dispatch, error => error === sentinel);
      else assert.throws(dispatch, { name: 'TypeError', message: 'Invalid DOM boundary value: expected u32' });
      assert.deepEqual(original, { tasks: [], filter: 0, next_id: 43 });
      assert.deepEqual(replacement, { tasks: [], filter: 1, next_id: 44 });
      return { events, exit };
    } finally {
      stop();
    }
  } finally {
    for (const [label, descriptor] of previous) {
      if (descriptor) Object.defineProperty(globalThis, label, descriptor);
      else delete globalThis[label];
    }
  }
}

export function compareClick(checked, legacy, shared) {
  return cases.map(([name, attribute, events, exit]) => {
    const baseline = observe(checked, legacy, name, attribute, exit);
    assert.deepEqual(baseline, { events, exit }, 'legacy ' + name);
    const candidate = observe(checked, shared, name, attribute, exit);
    assert.deepEqual(candidate, baseline, 'shared ' + name);
    return { name, ...candidate };
  });
}
