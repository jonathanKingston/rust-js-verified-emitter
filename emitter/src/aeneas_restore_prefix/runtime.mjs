import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { mount_restore_prefix as restore } from './restore-prefix.mjs';

function read(value, raw = 'fixture', parseValue = () => value) {
  const parse = JSON.parse;
  const original = Object.getOwnPropertyDescriptor(globalThis, 'localStorage');
  let reads = 0;
  try {
    Object.defineProperty(globalThis, 'localStorage', { configurable: true, value: {
      getItem(key) {
        assert.equal(key, 'todos-rust-llbc');
        reads++;
        return typeof raw === 'function' ? raw() : raw;
      },
    } });
    JSON.parse = parseValue;
    return restore();
  } finally {
    JSON.parse = parse;
    if (original) Object.defineProperty(globalThis, 'localStorage', original);
    else delete globalThis.localStorage;
    assert.equal(reads, 1);
  }
}

const task = (id, completed, title) => ({id, completed, title});
const snapshot = (version, next_id, tasks) => ({version, next_id, tasks});
const stable = [
  null, snapshot(1, 7, []),
  snapshot(1, 9, [task(1, true, ' \u0085λ\0🚀\u3000 '), task(6, false, 'task')]),
  snapshot(2, 9, [task(1, false, 'unused')]),
  snapshot(1, 0, [task(1, false, 'unused')]),
  snapshot(1, 9, [task(1, false, 'first'), task(1, true, 'duplicate')]),
  snapshot(1, 9, [task(9, false, 'too far')]),
  snapshot(1, 9, [task(1, false, '\u00a0\t\n')]),
  snapshot(1, 0xffffffff, [task(0xfffffffe, true, 'last')]),
];
const rows = stable.map((saved, i) => {
  const model = read(saved, i === 0 ? null : 'fixture');
  return [`${model.next_id},${model.filter}`, ...model.tasks.map(row =>
    [row.id, Number(row.done), Buffer.from(row.title).toString('hex')].join(','))].join(';');
});
assert.deepEqual(rows, readFileSync(new URL('./native-results.txt', import.meta.url), 'utf8').trimEnd().split('\n'));

function live(initial, during) {
  let observed = 0;
  return {
    get version() { observed++; return 1; },
    get next_id() { return 9; },
    get tasks() { return observed === 1 ? initial : during(); },
  };
}

const replacementTrace = [];
const initialTask = task(1, false, 'ignored');
const originalArray = [initialTask];
let arrays = 0;
const replacement = [task(2, true, ' replacement ')];
const fresh = live(originalArray, () => {
  replacementTrace.push(++arrays);
  return arrays === 2 ? replacement : originalArray;
});
assert.deepEqual(read(fresh), {tasks:[{id:2, done:true, title:'replacement'}], next_id:9, filter:0});
assert.deepEqual(replacementTrace, [1,2,3]);

const idReads = [];
const nextReads = [];
let versions = 0;
const fieldTrace = [];
const row = {
  get id() {
    if (versions === 1) return 1;
    const id = [1,2,4,9][idReads.length];
    idReads.push(id);
    fieldTrace.push('id');
    return id;
  },
  get completed() { if (versions > 1) fieldTrace.push('completed'); return true; },
  get title() { if (versions > 1) fieldTrace.push('title'); return 'row'; },
};
assert.deepEqual(read({
  get version() { versions++; return 1; },
  get next_id() {
    if (versions === 1) return 3;
    const id = [3,12,15][nextReads.length];
    nextReads.push(id);
    return id;
  },
  tasks:[row],
}), {tasks:[{id:4, done:true, title:'row'}], next_id:15, filter:0});
assert.deepEqual(idReads, [1,2,4,9]);
assert.deepEqual(nextReads, [3,12,15]);
assert.deepEqual(fieldTrace, ['title','id','id','id','completed','id']);

const boundTrace = [];
const changingLength = new Proxy(originalArray, { get(array, key, receiver) {
  boundTrace.push(key);
  if (key === 'length') return boundTrace.length === 1 ? 1 : 0;
  return Reflect.get(array, key, receiver);
} });
assert.throws(() => read(live(originalArray, () => changingLength)), {name:'Error', message:'Rust panic'});
assert.deepEqual(boundTrace, ['length','length']);

const tooWide = [];
const firstIndex = new RangeError('live proxy index');
const oversized = new Proxy([], { get(_array, key) {
  tooWide.push(key);
  if (key === 'length') return 2 ** 32;
  if (key === '0') throw firstIndex;
  assert.fail(`unexpected read: ${String(key)}`);
} });
assert(Array.isArray(oversized));
assert.throws(() => read(live([], () => oversized)), error => error === firstIndex);
assert.deepEqual(tooWide, ['length','length','0']);

const empty = {tasks:[], next_id:1, filter:0};
const readError = new Error('unavailable storage');
let parses = 0;
assert.deepEqual(read(null, () => { throw readError; }, () => ++parses), empty);
assert.equal(parses, 0);
assert.deepEqual(read(null, 'fixture', () => { throw new SyntaxError('malformed JSON'); }), empty);
assert.deepEqual(read(snapshot(1, 9, [{id: 1, done: false, title: 'wrong nominal wire fields'}])), empty);
const schemaError = new RangeError('schema getter');
assert.throws(() => read({
  get version() { throw schemaError; },
  get next_id() { assert.fail('schema validation passed failed version'); },
  get tasks() { assert.fail('storage ran after failed validation'); },
}), error => error === schemaError);

const selectedRow = task(2, true, ' owned ');
const selectedRows = [selectedRow];
const wireTrace = [];
const guardArray = new Proxy([], { get(_array, key) {
  wireTrace.push(['guard', key]);
  if (key === 'length') return 2 ** 32;
  assert.fail('the guard array was reused for indexing');
} });
const selectedArray = new Proxy(selectedRows, { get(array, key, receiver) {
  wireTrace.push(['lookup', key]);
  return key === 'length' ? 2 ** 32 : Reflect.get(array, key, receiver);
} });
const stopArray = new Proxy([], { get(array, key, receiver) {
  wireTrace.push(['stop', key]);
  return Reflect.get(array, key, receiver);
} });
let projected = 0;
const owned = read(live([], () => [guardArray, selectedArray, stopArray][projected++]));
assert.deepEqual(wireTrace, [['guard', 'length'], ['lookup', 'length'], ['lookup', '0'], ['stop', 'length']]);
selectedRow.id = 3;
selectedRow.title = 'wire mutation';
selectedRows.push(task(7, false, 'more wire data'));
assert.deepEqual(owned, {tasks:[{id:2, done:true, title:'owned'}], next_id:9, filter:0});
assert.equal(owned.tasks.length, 1);

const late = new TypeError('fourth task ID');
const interrupted = [];
let observations = 0;
const throwing = [{
  get title() { interrupted.push('title'); return 'late'; },
  get completed() { interrupted.push('completed'); return true; },
  get id() {
    interrupted.push('id');
    if (++observations === 4) throw late;
    return 1;
  },
}];
assert.throws(() => read(live(originalArray, () => {
  interrupted.push('tasks');
  return throwing;
})), error => error === late);
assert.deepEqual(interrupted, ['tasks','tasks','title','id','id','id','completed','id']);

// These are body observations after the one authorized schema check. Distinguish
// both array identities, and replace the row in its parent after it is captured.
const schedule = [
  'version', 'next_id', 'tasks:guard', 'guard:length', 'tasks:lookup', 'lookup:length',
  'lookup:0', 'title', 'id', 'id', 'next_id', 'id', 'completed', 'id',
  'tasks:exit', 'exit:length', 'next_id',
];
function scheduledRead(record, failureAt, cause) {
  const observe = (site, value) => {
    record.push(site);
    if (record.length === failureAt) throw cause;
    return value;
  };
  let versions = 0;
  let projection = 0;
  const item = {
    get title() {
      const title = observe('title', ' kept ');
      backing[0] = task(6, false, 'replaced');
      return title;
    },
    get id() { return observe('id', 2); },
    get completed() { return observe('completed', true); },
  };
  const backing = [item];
  const arrays = ['guard', 'lookup', 'exit'].map((name, i) => [name, new Proxy(i === 1 ? backing : [], {
    get(target, key, receiver) {
      const value = key === 'length' ? (name === 'exit' ? 0 : 2 ** 32) : Reflect.get(target, key, receiver);
      return observe(name + ':' + key, value);
    },
  })]);
  return read({
    get version() { return ++versions === 1 ? 1 : observe('version', 1); },
    get next_id() { return versions === 1 ? 9 : observe('next_id', 9); },
    get tasks() {
      if (versions === 1) return [];
      const [name, array] = arrays[projection++];
      return observe('tasks:' + name, array);
    },
  });
}
const complete = [];
assert.deepEqual(scheduledRead(complete, 0), {tasks:[{id:2, done:true, title:'kept'}], next_id:9, filter:0});
assert.deepEqual(complete, schedule);
for (const Cause of [TypeError, RangeError]) {
  for (const [index, site] of schedule.entries()) {
    const prefix = [];
    const cause = new Cause(site);
    assert.throws(() => scheduledRead(prefix, index + 1, cause), error => error === cause);
    assert.deepEqual(prefix, schedule.slice(0, index + 1));
  }
}
console.log('Nine native/Oxc stable cases and ten live storage controls passed.');
console.log('The full 17-observation trace and 34 ordered getter exception controls passed.');
