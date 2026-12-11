// Focused replay on the existing checked on_event(App, u32, u32) boundary.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';
import {replay} from './aeneas_todo_event_replay.mjs';

assert.equal(process.argv.length, 6, 'expected MIXED DOM_CHECKED LEGACY NATIVE_TRACES');
const [mixedPath, hostPath, legacyPath, traces] = process.argv.slice(2).map(path => resolve(path));
const load = path => import(pathToFileURL(path));
const [mixed, host, legacy] = await Promise.all([load(mixedPath), load(hostPath), load(legacyPath)]);
assert.deepEqual(Object.keys(mixed).sort(), ['mount', 'on_event', 'unmount']);
const native = readFileSync(traces, 'utf8');
// The private read-only queries are the legacy/native control. Every event
// trace invokes the mixed module's real public browser export.
const result = replay(host, {...legacy, on_event: mixed.on_event}, native);

function completeRender(onEvent) {
  const trace = [];
  const unexpected = new Error('DoubleClick must not write storage');
  globalThis.localStorage = {setItem() { throw unexpected; }};
  class Node {
    attributes = new Map();
    children = new Map();
    firstElementChild = null;
    nextElementSibling = null;
    setAttribute(key, value) { this.attributes.set(key, value); }
    getAttribute(key) { return this.attributes.get(key) ?? null; }
    querySelector(selector) { return this.children.get(selector) ?? null; }
    focus() { trace.push('focus'); }
  }
  globalThis.Element = Node;
  globalThis.HTMLElement = Node;
  globalThis.HTMLInputElement = Node;
  const row = new Node();
  row.setAttribute('data-id', '3');
  const toggle = new Node();
  const label = new Node();
  const edit = new Node();
  row.children.set('.toggle', toggle);
  row.children.set('label', label);
  row.children.set('.edit', edit);
  const list = new Node();
  list.firstElementChild = row;
  const nodes = new Map([
    ['#main', new Node()], ['#footer', new Node()], ['.clear-completed', new Node()],
    ['.toggle-all', new Node()], ['.todo-count strong', new Node()],
    ['.todo-count span', new Node()], ["a[href='#/']", new Node()],
    ["a[href='#/active']", new Node()], ["a[href='#/completed']", new Node()],
    ['.todo-list', list],
  ]);
  globalThis.document = {
    querySelector(selector) { trace.push('query ' + selector); return nodes.get(selector) ?? null; },
  };
  const makeModel = title => ({tasks: [{id: 3, title, done: false}], filter: 0, next_id: 4});
  const initial = makeModel('initial');
  const afterLabel = makeModel('after label');
  const afterSetter = makeModel('after setter');
  const afterEditingRead = makeModel('after editing read');
  let model = initial;
  let editing = null;
  let wrote = false;
  const app = {
    listeners: [],
    get model() {
      if (wrote) trace.push('capture model');
      return model;
    },
    get editing() {
      if (wrote) {
        trace.push('capture editing');
        model = afterEditingRead;
        wrote = false;
      }
      return editing;
    },
    set editing(value) {
      trace.push('write editing');
      editing = value;
      model = afterSetter;
      wrote = true;
    },
  };
  label.closest = selector => {
    trace.push(selector);
    if (selector === '.todo-list label') {
      model = afterLabel;
      return label;
    }
    assert.equal(selector, 'li[data-id]');
    return row;
  };
  globalThis.Event = class {
    get target() { return label; }
  };
  let listener;
  globalThis.window = {
    addEventListener(name, dispatch) { assert.equal(name, 'dblclick'); listener = dispatch; },
    removeEventListener(name, dispatch) { assert.equal(name, 'dblclick'); assert.equal(dispatch, listener); },
  };
  const stop = host.start(
    () => { host.dom_listen(0, 'dblclick', 3); return app; },
    (original, code, event) => {
      assert.equal(original, app);
      assert.equal(onEvent(original, code, event), undefined);
    },
    () => {},
  );
  try { listener(new Event()); } finally { stop(); }
  assert.deepEqual(trace.slice(0, 6),
    ['.todo-list label', 'li[data-id]', 'write editing', 'capture model', 'capture editing', 'query #main']);
  assert.equal(model, afterEditingRead);
  assert.equal(editing.value, 3);
  assert.equal(list.firstElementChild, row);
  assert.equal(row.children.get('.edit'), edit);
  assert.equal(label.textContent, 'after setter');
  assert.equal(edit.value, 'after setter');
  assert.equal(row.getAttribute('class'), 'editing');
  assert.equal(trace.filter(step => step === 'focus').length, 1);
  return {trace, renderedTitle: label.textContent, editValue: edit.value};
}
result.success = completeRender(mixed.on_event);
assert.deepEqual(result.success, completeRender(legacy.on_event));
console.log(JSON.stringify(result, null, 2));
