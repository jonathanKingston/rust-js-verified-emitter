import assert from 'node:assert/strict';
import {pathToFileURL} from 'node:url';

let emitted = '';
for await (const chunk of process.stdin) emitted += chunk;
const url = pathToFileURL(process.env.AENEAS_MOUNT_CHECKED_DOM).href;
const {start} = await import(url);
const code = emitted.replaceAll('"./dom-checked.mjs"', JSON.stringify(url));
const compiled = await import(
  'data:text/javascript;base64,' + Buffer.from(code).toString('base64'),
);
assert.deepEqual(Object.keys(compiled), ['mount_listener_fixture', 'unmount_listener_fixture']);
const {mount_listener_fixture: mount, unmount_listener_fixture: unmount} = compiled;

const trace = [];
const failure = new Error('registration failed');
let failOn;
class Target extends EventTarget {
  constructor(label) {
    super();
    this.label = label;
  }
  addEventListener(kind, listener) {
    trace.push(['register', this.label, kind]);
    if (kind === failOn) throw failure;
    super.addEventListener(kind, listener);
    if (kind === 'submit') listener(new Event(kind));
  }
  removeEventListener(kind, listener) {
    trace.push(['detach', this.label, kind]);
    return super.removeEventListener(kind, listener);
  }
}
const element = new Target('element');
globalThis.Element = Target;
globalThis.window = new Target('window');
globalThis.document = {
  querySelector(selector) {
    assert.equal(selector, '.todoapp');
    return element;
  },
};

const kinds = ['submit', 'change', 'click', 'dblclick', 'focusout', 'keydown', 'hashchange'];
const registrations = kinds.map((kind, i) => ['register', i === 6 ? 'window' : 'element', kind]);
const removals = registrations.map(([, target, kind]) => ['detach', target, kind]);
const handled = [];
let finished;
const stop = start(mount, (app, action) => {
  handled.push(action);
  assert.equal(app.listeners.length, 7);
  assert.deepEqual(app.listeners.map(listener => listener.raw), [1, 2, 3, 4, 5, 6, 7]);
  assert.equal(app.editing, null);
  assert.deepEqual(app.model, {tasks: [], next_id: 1, filter: 0});
  if (!finished) finished = app;
}, app => {
  assert.equal(app, finished);
  unmount(app);
  assert.deepEqual(app.listeners, []);
});
assert.deepEqual(trace, registrations);
assert.deepEqual(handled, [0]);
window.dispatchEvent(new Event('hashchange'));
assert.deepEqual(handled, [0, 6]);
stop();
assert.deepEqual(trace, registrations.concat(removals));
window.dispatchEvent(new Event('hashchange'));
assert.deepEqual(handled, [0, 6]);

trace.length = 0;
failOn = 'click';
assert.throws(() => start(
  mount,
  () => assert.fail('the frame released an event before a successful mount'),
  () => assert.fail('the failed mount published an App to unmount'),
), error => error === failure);
assert.deepEqual(trace, registrations.slice(0, 3).concat(removals.slice(0, 2)));
element.dispatchEvent(new Event('submit'));
assert.deepEqual(handled, [0, 6]);
