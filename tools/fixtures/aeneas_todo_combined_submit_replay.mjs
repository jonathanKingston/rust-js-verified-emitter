// Invoke the checked arm and the original legacy dispatcher in real host frames.
import assert from 'node:assert/strict';
import {checked_submit} from './checked-submit.mjs';
import {on_event as legacy} from './legacy.mjs';
import * as host from './dom-checked.mjs';

const cases = ['prevent', 'query', 'value', 'model', 'empty', 'initial-max', 'push-get',
  'push-call', 'last-read', 'last-overflow', 'setter', 'clear', 'save', 'fresh-model',
  'fresh-editing', 'render'];

function run(arm, mode) {
  const trace = [], marker = {mode}, tasks = [];
  const saved = [];
  let active = false, reads = 0, next = 5, contents = '  café 🦀  ';
  let switched = false, afterSave = false, handler;
  let writtenNext;
  const captured = {
    filter: 0,
    get tasks() { if (active) trace.push('tasks'); return tasks; },
    get next_id() {
      if (!active) return next;
      trace.push('next:' + ++reads);
      if (mode === 'initial-max' && reads === 1 || mode === 'last-overflow' && reads === 3) return 0xffffffff;
      if (mode === 'last-read' && reads === 3) throw marker;
      return [0, 42, 43, 47][reads] ?? next;
    },
    set next_id(value) {
      trace.push('next-set');
      if (mode === 'setter') throw marker;
      writtenNext = next = value;
    },
  };
  Object.defineProperty(tasks, 'push', { get() {
    trace.push('push-get');
    if (mode === 'push-get') throw marker;
    return function (task) {
      assert.equal(this, tasks);
      trace.push('push');
      Array.prototype.push.call(tasks, task);
      if (mode === 'push-call') throw marker;
    };
  }});
  const original = {tasks: [], next_id: 1, filter: 0};
  const saveModel = {tasks: [{id: 7, done: true, title: 'fresh save'}], next_id: 8, filter: 0};
  const renderModel = {tasks: [], next_id: 9, filter: 0};
  let current = original;
  const app = {
    listeners: [],
    get model() {
      if (active) {
        trace.push(current === captured ? 'model-capture' : current === saveModel ? 'model-save' : 'model-render');
        if (mode === 'model' && current === captured || mode === 'fresh-model' && afterSave) throw marker;
      }
      return current;
    },
    get editing() {
      if (active && afterSave) {
        trace.push('editing');
        if (mode === 'fresh-editing') throw marker;
      }
      return null;
    },
  };
  class Element {
    get value() {
      trace.push('value');
      if (mode === 'value') throw marker;
      current = captured;
      return mode === 'empty' ? ' \n\t' : contents;
    }
    set value(value) {
      trace.push('clear');
      assert.equal(value, '');
      if (mode === 'clear') throw marker;
      contents = value;
      current = saveModel;
      switched = true;
    }
  }
  class Event {
    preventDefault() {
      active = true;
      trace.push('prevent');
      if (mode === 'prevent') throw marker;
    }
  }
  const field = new Element();
  globalThis.Element = globalThis.HTMLElement = globalThis.HTMLInputElement = Element;
  globalThis.Event = Event;
  globalThis.document = {querySelector(selector) {
    trace.push('query:' + selector);
    if (mode === 'query') throw marker;
    if (selector === '.new-todo') return field;
    assert.equal(selector, '#main');
    throw marker;
  }};
  globalThis.window = {
    addEventListener(name, listener) { assert.equal(name, 'submit'); handler = listener; },
    removeEventListener(name, listener) { assert.equal(name, 'submit'); assert.equal(handler, listener); },
  };
  globalThis.localStorage = {setItem(key, text) {
    trace.push('save');
    assert.equal(key, 'todos-rust-llbc');
    assert.deepEqual(JSON.parse(text), {version: 1, next_id: 8, tasks: [{id: 7, completed: true, title: 'fresh save'}]});
    if (mode === 'save') throw marker;
    saved.push(JSON.parse(text));
    afterSave = true;
    current = renderModel;
  }};
  const stop = host.start(() => { host.dom_listen(0, 'submit', 0); return app; }, arm, () => {});
  let error;
  try { handler(new Event()); } catch (caught) { error = caught; } finally { stop(); }
  const result = error === marker ? 'same-error' : error?.message ?? 'return';
  if (mode === 'empty' || mode === 'initial-max') assert.equal(result, 'return');
  else if (mode === 'last-overflow') assert.equal(result, 'Rust panic');
  else assert.equal(result, 'same-error', mode);
  const didAppend = cases.indexOf(mode) >= cases.indexOf('push-call');
  assert.deepEqual([...tasks], didAppend ? [{id: 43, done: false, title: 'café 🦀'}] : []);
  assert.equal(writtenNext, cases.indexOf(mode) >= cases.indexOf('clear') ? 48 : undefined);
  assert.equal(switched, cases.indexOf(mode) >= cases.indexOf('save'));
  assert.equal(trace.includes('editing'), mode === 'fresh-editing' || mode === 'render');
  return {mode, trace, tasks: [...tasks], writtenNext, contents, saved, result};
}

const results = cases.map(mode => {
  const compiled = run((app, tag, raw) => { assert.equal(tag, 0); checked_submit(app, raw); }, mode);
  assert.deepEqual(compiled, run(legacy, mode), mode);
  return compiled;
});
console.log(JSON.stringify(results, null, 2));
