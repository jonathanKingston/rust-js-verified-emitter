// Test against the actual retained checked host. Only the DOM objects are fixtures.
import assert from 'node:assert/strict';

const max = 0xffffffff;
const label = '.todo-list label';
const row = 'li[data-id]';
const selector = '.λ🦀';

function inEvent(host, target, run) {
  class TestEvent {
    get target() { return target; }
  }
  globalThis.Event = TestEvent;
  globalThis.Element = target.constructor;
  let dispatch;
  globalThis.window = {
    addEventListener(kind, listener) {
      assert.equal(kind, 'dblclick');
      dispatch = listener;
    },
    removeEventListener(kind, listener) {
      assert.equal(kind, 'dblclick');
      assert.equal(listener, dispatch);
    },
  };
  const stop = host.start(
    () => { host.dom_listen(0, 'dblclick', 3); },
    (_, action, handle) => {
      assert.equal(action, 3);
      run(handle);
    },
    () => {},
  );
  try { dispatch(new TestEvent()); } finally { stop(); }
}

export function replay(host, legacy, nativeText) {
  const native = nativeText.trimEnd().split('\n').map(line => line.split('\t'));
  const queries = [];
  for (const [helper, mode] of native) {
    const trace = [];
    const closestError = new Error('closest-error');
    const idError = new Error('id-error');
    class Node {
      closest(value) {
        trace.push(value);
        if (mode === 'closest-error') throw closestError;
        return mode === 'miss' ? null : this;
      }
      getAttribute(name) {
        assert.equal(name, 'data-id');
        trace.push('id');
        if (mode === 'id-error') throw idError;
        return String(mode === 'zero' ? 0 : max);
      }
    }
    let value;
    try {
      inEvent(host, new Node(), handle => {
        const event = {raw: handle};
        value = helper === 'matches' ? legacy.matches(event, selector) : legacy.targetId(event)?.value ?? null;
      });
    } catch (error) {
      assert.equal(error, mode === 'closest-error' ? closestError : idError);
      value = error.message;
    }
    queries.push([helper, mode, String(value), trace.join(',')]);
  }
  assert.equal(native.length, 8);
  assert.deepEqual(queries, native);

  const doubleClick = {};
  for (const mode of [
    'miss', 'missing-row', 'zero-id', 'max-id', 'target-error', 'id-error', 'setter-error',
    'label-mutates-then-throws', 'label-mutates-then-matches',
  ]) {
    const marker = new Error(mode);
    const trace = [];
    const original = {value: 17};
    let editing = original;
    const originalModel = {tasks: [], filter: 0, next_id: 1};
    const replacementModel = {tasks: [], filter: 0, next_id: 2};
    const hostEditing = {value: 29};
    let model = originalModel;
    globalThis.document = {
      querySelector() {
        trace.push('render');
        throw marker;
      },
    };
    globalThis.localStorage = {setItem() { assert.fail('DoubleClick must not save'); }};
    class Node {
      closest(value) {
        trace.push(value);
        if (value === label) {
          if (mode === 'label-mutates-then-throws' || mode === 'label-mutates-then-matches') {
            trace.push('host updates app');
            model = replacementModel;
            editing = hostEditing;
            if (mode === 'label-mutates-then-throws') throw marker;
          }
          return mode === 'miss' ? null : this;
        }
        assert.equal(value, row);
        if (mode === 'target-error') throw marker;
        return mode === 'missing-row' ? null : this;
      }
      getAttribute(name) {
        assert.equal(name, 'data-id');
        trace.push('id');
        if (mode === 'id-error') throw marker;
        return String(mode === 'zero-id' ? 0 : max);
      }
    }
    const app = {
      get model() {
        trace.push(model === replacementModel ? 'replacement model' : 'model');
        return model;
      },
      listeners: [],
      get editing() { trace.push('editing'); return editing; },
      set editing(value) {
        trace.push('write');
        if (mode === 'setter-error') throw marker;
        editing = value;
      },
    };
    legacy.on_event(app, 7, 0);
    const beforeHandler = trace.splice(0);
    assert(beforeHandler.includes('model') && beforeHandler.includes('editing'));
    assert(beforeHandler.every(step => step === 'model' || step === 'editing'));
    const call = () => inEvent(host, new Node(), handle => legacy.on_event(app, 3, handle));
    if (mode === 'miss') call();
    else assert.throws(call, error => error === marker);
    const observe = [...beforeHandler, label];
    const select = [...observe, row];
    const idRead = [...select, 'id'];
    const render = ['write', 'model', 'editing', 'render'];
    const expected = {
      miss: observe,
      'missing-row': [...select, ...render],
      'zero-id': [...idRead, ...render],
      'max-id': [...idRead, ...render],
      'target-error': select,
      'id-error': idRead,
      'setter-error': [...idRead, 'write'],
      'label-mutates-then-throws': [...observe, 'host updates app'],
      'label-mutates-then-matches': [...observe, 'host updates app', row, 'id',
        'write', 'replacement model', 'editing', 'render'],
    };
    assert.deepEqual(trace, expected[mode], mode);
    const value = editing === original ? 'original' : editing?.value ?? null;
    assert.equal(value, {
      miss: 'original', 'missing-row': null, 'zero-id': null, 'max-id': max,
      'target-error': 'original', 'id-error': 'original', 'setter-error': 'original',
      'label-mutates-then-throws': 29, 'label-mutates-then-matches': max,
    }[mode]);
    doubleClick[mode] = {trace, editing: value};
  }
  return {queries, doubleClick};
}
