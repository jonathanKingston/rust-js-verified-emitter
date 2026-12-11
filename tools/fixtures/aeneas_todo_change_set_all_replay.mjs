// Exercise the unchanged event ABI through the real checked DOM binding.
import assert from 'node:assert/strict';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

assert.equal(process.argv.length, 5, 'expected CHECKED_MODULE DOM_CHECKED LEGACY_MODULE');
const load = path => import(pathToFileURL(resolve(path)));
const [mixed, host, legacy] = await Promise.all(process.argv.slice(2).map(load));
assert.deepEqual(Object.keys(mixed).sort(), ['mount', 'on_event', 'unmount']);

function replay(onEvent, mode) {
  const trace = [];
  const stored = [];
  const marker = {mode};
  class Node {
    attributes = new Map();
    children = new Map();
    firstElementChild = null;
    nextElementSibling = null;
    setAttribute(key, value) { this.attributes.set(key, value); }
    getAttribute(key) { return this.attributes.get(key) ?? null; }
    querySelector(selector) { return this.children.get(selector) ?? null; }
  }
  globalThis.Element = globalThis.HTMLElement = globalThis.HTMLInputElement = Node;
  let firstDone = mode === 'equal';
  const first = {
    id: 1,
    title: 'captured',
    get done() { return firstDone; },
    set done(value) { trace.push('write captured row'); firstDone = value; },
  };
  const second = {id: 2, title: 'second', done: false};
  const capturedRows = mode === 'equal' ? [first] : [first, second];
  const captured = {tasks: capturedRows, filter: 0, next_id: 3};
  const toSave = {tasks: [{id: 1, title: 'fresh save', done: false}], filter: 0, next_id: 4};
  const toRender = {tasks: [{id: 1, title: 'fresh render', done: true}], filter: 0, next_id: 5};
  let current = captured;
  let live = false;
  const app = {
    listeners: [],
    editing: null,
    get model() {
      if (live) trace.push('observe ' + (current === toSave ? 'save model' : 'render model'));
      return current;
    },
  };
  const toggle = new Node();
  toggle.closest = selector => {
    trace.push(selector);
    if (mode === 'closest-throws') throw marker;
    assert.ok(selector === '.toggle-all' || mode === 'miss' && selector === '.toggle');
    return mode === 'miss' ? null : toggle;
  };
  Object.defineProperty(toggle, 'checked', {get() {
    trace.push('read checked');
    if (mode === 'checked-throws') throw marker;
    if (mode === 'late-index-throws') {
      Object.defineProperty(capturedRows, '1', {get() { trace.push('late index'); throw marker; }});
    }
    live = true;
    current = toSave;
    return true;
  }});

  const row = new Node();
  row.setAttribute('data-id', '1');
  const label = new Node();
  row.children.set('label', label);
  row.children.set('.toggle', new Node());
  row.children.set('.edit', new Node());
  const list = new Node();
  list.firstElementChild = row;
  const nodes = new Map([
    ['#main', new Node()], ['#footer', new Node()], ['.clear-completed', new Node()],
    ['.toggle-all', new Node()], ['.todo-count strong', new Node()], ['.todo-count span', new Node()],
    ["a[href='#/']", new Node()], ["a[href='#/active']", new Node()], ["a[href='#/completed']", new Node()],
    ['.todo-list', list],
  ]);
  globalThis.document = {querySelector(selector) {
    trace.push('query ' + selector);
    if (mode === 'render-throws') throw marker;
    return nodes.get(selector) ?? null;
  }};
  globalThis.localStorage = {setItem(key, value) {
    trace.push('save');
    assert.equal(key, 'todos-rust-llbc');
    stored.push(JSON.parse(value));
    current = toRender;
  }};
  globalThis.Event = class {get target() { return toggle; }};
  let listener;
  globalThis.window = {
    addEventListener(name, dispatch) { assert.equal(name, 'change'); listener = dispatch; },
    removeEventListener(name, dispatch) { assert.equal(name, 'change'); assert.equal(dispatch, listener); },
  };
  const stop = host.start(
    () => { host.dom_listen(0, 'change', 1); return app; },
    (same, action, handle) => {
      assert.equal(same, app);
      assert.equal(action, 1);
      assert.equal(onEvent(same, action, handle), undefined);
    },
    () => {},
  );
  try {
    if (mode.endsWith('-throws')) {
      assert.throws(() => listener(new Event()), error => error === marker);
    } else {
      listener(new Event());
    }
  } finally {
    stop();
  }

  assert.equal(firstDone, !['miss', 'closest-throws', 'checked-throws'].includes(mode), mode);
  assert.equal(second.done, ['success', 'render-throws'].includes(mode), mode);
  assert.equal(list.firstElementChild, row, mode);
  if (mode === 'success' || mode === 'render-throws') {
    assert.deepEqual(stored, [{version: 1, next_id: 4, tasks: [{id: 1, completed: false, title: 'fresh save'}]}]);
    assert.deepEqual(trace.slice(0, 7), [
      '.toggle-all', 'read checked', 'write captured row', 'observe save model',
      'save', 'observe render model', 'query #main',
    ]);
  } else {
    assert.deepEqual(stored, []);
  }
  if (mode === 'miss') assert.deepEqual(trace, ['.toggle-all', '.toggle']);
  if (mode === 'closest-throws') assert.deepEqual(trace, ['.toggle-all']);
  if (mode === 'checked-throws') assert.deepEqual(trace, ['.toggle-all', 'read checked']);
  if (mode === 'late-index-throws') {
    assert.deepEqual(trace, ['.toggle-all', 'read checked', 'write captured row', 'late index']);
  }
  if (mode === 'equal') {
    assert.deepEqual(trace.slice(0, 4), ['.toggle-all', 'read checked', 'observe save model', 'query #main']);
    assert.equal(label.textContent, 'fresh save');
  }
  if (mode === 'success') {
    assert.equal(label.textContent, 'fresh render');
    assert.equal(row.getAttribute('class'), 'completed');
  }
  return {trace, stored, firstDone, secondDone: second.done, renderedTitle: label.textContent ?? null};
}

const cases = ['success', 'miss', 'equal', 'closest-throws', 'checked-throws', 'late-index-throws', 'render-throws'];
const results = {};
for (const mode of cases) {
  results[mode] = replay(mixed.on_event, mode);
  assert.deepEqual(results[mode], replay(legacy.on_event, mode), mode);
}
console.log(JSON.stringify(results, null, 2));
