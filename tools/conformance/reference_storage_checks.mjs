// Bounded results: RESULTS.md. This tests ordinary objects only; property getters,
// proxies, reentrancy and alias rejection remain separate boundary-policy gaps.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {pathToFileURL} from 'node:url';

const arguments_ = process.argv.slice(2);
const observeAlias = arguments_.includes('--observe-same-object');
const positional = arguments_.filter(value => value !== '--observe-same-object');
const [native, ...specifications] = positional;
const roots = ['local_call', 'write_then_check', 'observe_then_write', 'nested_call', 'distinct_arguments'];
if (!native || !specifications.length) {
  throw new Error('usage: node reference_storage_checks.mjs NATIVE MODULE.mjs | ROOT=MODULE.mjs ... [--observe-same-object]');
}
const functions = new Map();
for (const specification of specifications) {
  const equals = specification.indexOf('=');
  const selected = equals === -1 ? roots : [specification.slice(0, equals)];
  const path = equals === -1 ? specification : specification.slice(equals + 1);
  const module = await import(pathToFileURL(path).href);
  for (const root of selected) {
    assert(roots.includes(root), `unknown root ${root}`);
    if (equals !== -1) assert.equal(typeof module[root], 'function', `missing export ${root}`);
    if (typeof module[root] === 'function') {
      assert(!functions.has(root), `duplicate module for ${root}`);
      functions.set(root, module[root]);
    }
  }
}
assert(functions.size > 0, 'no probe exports found');
const cases = [];
for (const left of [0, 4, 0xfffffffe, 0xffffffff]) {
  cases.push(['local_call', left]);
  cases.push(['write_then_check', left, 19]);
  cases.push(['observe_then_write', left, 19]);
  cases.push(['nested_call', left, 19, 23]);
  cases.push(['distinct_arguments', 31, 19, left, 29]);
}
const selectedCases = cases.filter(([root]) => functions.has(root));
const nativeLines = execFileSync(native, [], {
  input: selectedCases.map(row => row.join(' ')).join('\n') + '\n',
  encoding: 'utf8',
  timeout: 10000,
}).trim().split('\n');
assert.equal(nativeLines.length, selectedCases.length);

function outcome(action) {
  try {
    const value = action();
    return {outcome: 'ok', result: value === undefined ? null : value};
  } catch (error) {
    assert.equal(error.constructor, Error);
    assert.equal(error.message, 'Rust panic');
    return {outcome: 'panic', result: null};
  }
}
function execute([root, ...values]) {
  const action = functions.get(root);
  if (root === 'local_call') return outcome(() => action(values[0]));
  const pair = {left: values[0], right: values[1]};
  if (root === 'write_then_check' || root === 'observe_then_write') {
    return {...outcome(() => action(pair)), pair};
  }
  if (root === 'nested_call') {
    const outer = {pair, saved: values[2]};
    const result = outcome(() => action(outer));
    assert.equal(outer.pair, pair, 'nested call must preserve caller storage identity');
    return {...result, outer};
  }
  const second = {left: values[2], right: values[3]};
  assert.notEqual(pair, second);
  return {...outcome(() => action(pair, second)), first: pair, second};
}
for (const [index, row] of selectedCases.entries()) {
  assert.deepEqual(execute(row), JSON.parse(nativeLines[index]), row.join(' '));
}
console.log(`${selectedCases.length} native/legacy ordinary-object storage observations matched across ${functions.size} roots.`);

if (observeAlias) {
  if (!functions.has('distinct_arguments')) {
    console.log('LEGACY-JS-ONLY same-object alias observation skipped: distinct_arguments not supplied.');
  } else {
    // Never sent to native Rust: constructing two simultaneous mutable aliases
    // there would violate Rust's borrow validity. Record behavior, without
    // treating it as a source-conformance result or fixing a future ABI policy.
    const pair = {left: 31, right: 19};
    const observed = outcome(() => functions.get('distinct_arguments')(pair, pair));
    console.log('LEGACY-JS-ONLY same-object alias observation (no valid-Rust parity claim): ' + JSON.stringify({...observed, pair}));
  }
}
