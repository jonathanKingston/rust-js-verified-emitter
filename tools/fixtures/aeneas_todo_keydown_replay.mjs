// Run the exact public roots inside their checked event-handle frame. Stop at
// the first finish_edit operation after the dispatch handoff.
import assert from 'node:assert/strict';

const target = ['target', 'closest:.edit'];
const key = [...target, 'key'];
const prevent = [...key, 'prevent'];
const finish = [...prevent, 'editing:1', 'editing:2', 'target', 'closest:li[data-id]'];
const cases = [
  ['inactive', 'Enter', [], 'ok'],
  ['target-error', 'Enter', ['target'], 'sentinel'],
  ['closest-error', 'Enter', target, 'sentinel'],
  ['unmatched', 'Enter', target, 'ok'],
  ['key-error', 'Enter', key, 'sentinel'],
  ['invalid-text', '\ud800', key, 'text'],
  ['other-key', 'enter', key, 'ok'],
  ['unicode-key', '⎋', key, 'ok'],
  ['prevent-error', 'Enter', prevent, 'sentinel'],
  ['enter', 'Enter', finish, 'sentinel'],
  ['escape', 'Escape', finish, 'sentinel'],
  ['editing-cleared-by-prevent', 'Enter', [...prevent, 'editing:1'], 'ok'],
  ['editing-read-error', 'Escape', [...prevent, 'editing:1'], 'sentinel'],
];

function observe(checked, onEvent, name, keyValue, exit) {
  const sentinel = new Error('first deliberate failure');
  const events = [];
  const original = { value: 42 };
  let editing = name === 'inactive' ? null : original;
  let prevented = false;
  let editingReads = 0;
  let listener;
  const app = {
    model: { tasks: [], filter: 0, next_id: 43 }, listeners: [],
    get editing() {
      if (prevented) {
        events.push('editing:' + ++editingReads);
        if (name === 'editing-read-error') throw sentinel;
      }
      return editing;
    },
    set editing(value) {
      events.push('unexpected editing write');
      editing = value;
    },
  };
  class Element {
    closest(selector) {
      events.push('closest:' + selector);
      if (name === 'closest-error' || selector === 'li[data-id]') throw sentinel;
      assert.equal(selector, '.edit');
      return name === 'unmatched' ? null : this;
    }
  }
  const element = new Element();
  class Event {
    get target() {
      events.push('target');
      if (name === 'target-error') throw sentinel;
      return element;
    }
    preventDefault() {
      events.push('prevent');
      if (name === 'prevent-error') throw sentinel;
      prevented = true;
      if (name === 'editing-cleared-by-prevent') editing = null;
    }
  }
  class KeyboardEvent extends Event {
    get key() {
      events.push('key');
      if (name === 'key-error') throw sentinel;
      return keyValue;
    }
  }
  const window = {
    addEventListener(kind, callback) {
      assert.equal(kind, 'keydown');
      listener = callback;
    },
    removeEventListener(kind, callback) {
      assert.equal(kind, 'keydown');
      assert.equal(callback, listener);
      listener = undefined;
    },
  };
  const globals = { window, Element, Event, KeyboardEvent };
  const previous = Object.keys(globals).map(key => [key, Object.getOwnPropertyDescriptor(globalThis, key)]);
  try {
    for (const [label, value] of Object.entries(globals)) {
      Object.defineProperty(globalThis, label, { value, configurable: true });
    }
    const stop = checked.start(() => {
      checked.dom_listen(0, 'keydown', 5);
      return app;
    }, onEvent, () => {});
    try {
      const dispatch = () => listener(new KeyboardEvent());
      if (exit === 'ok') assert.equal(dispatch(), undefined);
      else if (exit === 'sentinel') assert.throws(dispatch, error => error === sentinel);
      else assert.throws(dispatch, { name: 'TypeError', message: 'Invalid DOM boundary value: expected text' });
      assert.equal(editing, name === 'inactive' || name === 'editing-cleared-by-prevent' ? null : original);
      assert.deepEqual(app.model, { tasks: [], filter: 0, next_id: 43 });
      assert.deepEqual(app.listeners, []);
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

export function compareKeyDown(checked, legacy, shared) {
  return cases.map(([name, keyValue, events, exit]) => {
    const expected = { events, exit };
    const baseline = observe(checked, legacy, name, keyValue, exit);
    assert.deepEqual(baseline, expected, 'legacy ' + name);
    const candidate = observe(checked, shared, name, keyValue, exit);
    assert.deepEqual(candidate, baseline, 'shared ' + name);
    return { name, ...candidate };
  });
}
