// Exercise the actual public FocusOut and KeyDown entries through the checked
// event frame, ending at the first model read or the first cancel render query.
import assert from 'node:assert/strict';

const row = ['target', 'closest:li[data-id]'];
const id = [...row, 'get:data-id'];
const field = [...id, 'target', 'closest:.edit'];
const clear = [...field, 'clear'];
const title = [...clear, 'value'];
const cancel = ['target', 'closest:.edit', 'key', 'prevent', ...clear, 'model:old', 'editing', 'query:#main'];
const cases = [
  ['inactive', [], 'ok', null],
  ['no-row', row, 'ok', 42],
  ['row-error', row, 'sentinel', 42],
  ['wrong-row', id, 'ok', 42],
  ['zero-id', id, 'ok', 42],
  ['id-error', id, 'sentinel', 42],
  ['missing-field', field, 'ok', 42],
  ['field-error', field, 'sentinel', 42],
  ['clear-error', clear, 'sentinel', 42],
  ['value-error', title, 'sentinel', null],
  ['invalid-title', title, 'text', null],
  ['replace-editing', [...id, 'replace:editing', 'target', 'closest:.edit', 'clear', 'value'], 'sentinel', null],
  ['save', [...title, 'model:old'], 'sentinel', null],
  ['replace-model', [...title, 'replace:model', 'model:new'], 'sentinel', null],
  ['cancel', cancel, 'sentinel', null],
];

function observe(checked, onEvent, name, exit) {
  const sentinel = new Error('first deliberate failure');
  const events = [];
  const original = { tasks: [], filter: 0, next_id: 43 };
  const replacement = { tasks: [], filter: 1, next_id: 44 };
  let model = original;
  let editing = name === 'inactive' ? null : { value: 42 };
  let started = false;
  let listener;
  const app = {
    listeners: [],
    get model() {
      if (started) {
        events.push('model:' + (model === original ? 'old' : 'new'));
        if (name === 'save' || name === 'replace-model') throw sentinel;
      }
      return model;
    },
    get editing() {
      if (started) events.push('editing');
      return editing;
    },
    set editing(value) {
      events.push('clear');
      assert.equal(value, null);
      if (name === 'clear-error') throw sentinel;
      editing = value;
    },
  };
  class Element {
    closest(selector) {
      events.push('closest:' + selector);
      if (selector === 'li[data-id]') {
        if (name === 'row-error') throw sentinel;
        return name === 'no-row' ? null : this;
      }
      assert.equal(selector, '.edit');
      if (name === 'field-error') throw sentinel;
      return name === 'missing-field' ? null : input;
    }
    getAttribute(attribute) {
      events.push('get:' + attribute);
      assert.equal(attribute, 'data-id');
      if (name === 'id-error') throw sentinel;
      if (name === 'replace-editing') {
        editing = { value: 99 };
        events.push('replace:editing');
      }
      if (name === 'zero-id') return '0';
      return name === 'wrong-row' ? '17' : '42';
    }
  }
  class HTMLInputElement extends Element {
    get value() {
      events.push('value');
      if (name === 'value-error' || name === 'replace-editing') throw sentinel;
      if (name === 'replace-model') {
        model = replacement;
        events.push('replace:model');
      }
      return name === 'invalid-title' ? '\ud800' : 'unchanged until edit';
    }
  }
  const target = new Element();
  const input = new HTMLInputElement();
  class Event {
    get target() {
      started = true;
      events.push('target');
      return target;
    }
    preventDefault() {
      events.push('prevent');
      // Finish re-reads editing after KeyDown's preflight. Only record reads
      // once the suffix reaches real DOM access, as in the FocusOut entry.
      started = false;
    }
  }
  class KeyboardEvent extends Event {
    get key() {
      events.push('key');
      return 'Escape';
    }
  }
  const cancelling = name === 'cancel';
  const eventKind = cancelling ? 'keydown' : 'focusout';
  const globals = {
    Element, HTMLInputElement, Event, KeyboardEvent,
    window: {
      addEventListener(kind, callback) {
        assert.equal(kind, eventKind);
        listener = callback;
      },
      removeEventListener(kind, callback) {
        assert.equal(kind, eventKind);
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
      checked.dom_listen(0, eventKind, cancelling ? 5 : 4);
      return app;
    }, onEvent, () => {});
    try {
      const dispatch = () => listener(cancelling ? new KeyboardEvent() : new Event());
      if (exit === 'ok') assert.equal(dispatch(), undefined);
      else if (exit === 'sentinel') assert.throws(dispatch, error => error === sentinel);
      else assert.throws(dispatch, { name: 'TypeError', message: 'Invalid DOM boundary value: expected text' });
      assert.deepEqual(original, { tasks: [], filter: 0, next_id: 43 });
      assert.deepEqual(replacement, { tasks: [], filter: 1, next_id: 44 });
      return { events, exit, editing: editing?.value ?? null };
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

export function compareFocusOut(checked, legacy, shared) {
  return cases.map(([name, events, exit, editing]) => {
    const baseline = observe(checked, legacy, name, exit);
    assert.deepEqual(baseline, { events, exit, editing }, 'legacy ' + name);
    const candidate = observe(checked, shared, name, exit);
    assert.deepEqual(candidate, baseline, 'shared ' + name);
    return { name, ...candidate };
  });
}
