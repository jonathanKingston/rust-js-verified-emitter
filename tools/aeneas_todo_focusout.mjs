// Join the checked ID and keyboard receipts to the exact FocusOut source and live replay.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { copyFileSync, existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { requireKernelFalseClaim, requireLeanSuccess } from './lean_rejection.mjs';
import { compareFocusOut } from './fixtures/aeneas_todo_focusout_replay.mjs';

assert.equal(process.argv.length, 4,
  'usage: node tools/aeneas_todo_focusout.mjs CLICK_REPORT KEYDOWN_REPORT');
const [clickReport, keydownReport] = process.argv.slice(2).map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const fixture = name => join(root, 'tools/fixtures', name);
const read = path => readFileSync(path, 'utf8');
const json = path => JSON.parse(read(path));
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-focusout-'));
console.log(out);
const save = (name, content) => writeFileSync(join(out, name), content);
function stamp(path) {
  const bytes = readFileSync(path);
  return { bytes: bytes.length, sha256: createHash('sha256').update(bytes).digest('hex') };
}
function loadReport(path, proof) {
  const report = json(path);
  assert.equal(report.complete, true);
  const recordedSource = report.inputs.find(input => input.path.endsWith('/tools/fixtures/' + proof + '.lean'));
  assert.deepEqual(stamp(fixture(proof + '.lean')), { bytes: recordedSource.bytes, sha256: recordedSource.sha256 });
  const object = join(dirname(path), proof + '.olean');
  assert.deepEqual(stamp(object), report.objects[proof]);
  assert(report.kernel.some(check => check.name === proof && check.status === 0 && check.signal === null));
  return { report, object };
}
const click = loadReport(clickReport, 'AeneasTodoClick');
const keydown = loadReport(keydownReport, 'AeneasTodoKeyDown');
function retained(suffix) {
  const first = click.report.inputs.find(input => input.path.endsWith(suffix));
  const second = keydown.report.inputs.find(input => input.path.endsWith(suffix));
  assert.deepEqual(first, second, suffix);
  const { path, ...expected } = first;
  assert.deepEqual(stamp(path), expected);
  return path;
}
const lean = retained('/bin/lean');
const imports = retained('/lean-path');
const linkedSource = retained('/TodoDomLinked.lean');
const linkedObject = retained('/TodoDomLinked.olean');
const llbc = retained('/todo-dom.llbc');
const rust = ['browser-rust/todomvc/src/lib.rs', 'browser-rust/js-dom/src/lib.rs'].map(name => {
  const path = join(root, name);
  const expected = click.report.inputs.find(input => input.path.endsWith('/' + name));
  assert.deepEqual(stamp(path), { bytes: expected.bytes, sha256: expected.sha256 });
  return path;
});
const prefixObject = join(dirname(clickReport), 'AeneasTodoEventPrefix.olean');
assert.deepEqual(stamp(prefixObject), click.report.objects.AeneasTodoEventPrefix);
const prefixDir = dirname(retained('/CoreDispatchPrefix.olean'));
const handoff = json(retained('/handoff.json'));
const baseline = json(retained('/acceptance.json'));
const legacy = baseline.unaliased_legacy.path;
const shared = handoff.generatedArtifacts['todo-dom.mjs'].path;
const host = join(dirname(handoff.browserResults), 'web/dist/dom-checked.mjs');
const scalar = baseline.artifact.find(entry => entry.path.endsWith('/scalar.mjs')).path;
const approved = handoff.approvedBindings.path;
for (const path of [legacy, shared, host, scalar, approved]) assert.equal(retained(path), path);
const bindings = json(approved);
assert.deepEqual(bindings.imports.dom_value, ['./dom-checked.mjs', 'dom_value']);
assert.deepEqual(bindings.host_signatures.dom_value, [['u32'], 'text']);

const paths = [clickReport, keydownReport, click.object, keydown.object, prefixObject, lean, imports, linkedSource,
  linkedObject, llbc, legacy, shared, host, scalar, approved, ...rust, fileURLToPath(import.meta.url),
  fixture('AeneasTodoFocusOut.lean'), fixture('aeneas_todo_focusout_replay.mjs')];
const report = {
  complete: false,
  scope: 'Exact FocusOut source and save/cancel handoff. Legacy/LLBC checked-frame comparison stops before actual title/vector mutation or at the first cancel render query. No Aeneas-generated JS.',
  inputs: paths.map(path => ({ path, ...stamp(path) })), kernel: [], nodeVersion: process.version,
};
const record = () => save('report.json', JSON.stringify(report, null, 2) + '\n');
const env = {
  ...process.env,
  LEAN_PATH: [out, dirname(click.object), dirname(keydown.object), dirname(linkedObject), prefixDir,
    read(imports).trim()].join(delimiter),
};
function invoke(name, text) {
  const file = name + '.lean';
  save(file, text);
  const args = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out, '-o', name + '.olean', file];
  const result = spawnSync(lean, args, { cwd: out, env, timeout: 30_000, encoding: 'utf8' });
  save(name + '.stdout', result.stdout ?? '');
  save(name + '.stderr', result.stderr ?? '');
  report.kernel.push({ name, args, status: result.status, signal: result.signal, error: result.error?.message });
  record();
  return result;
}
const source = read(fixture('AeneasTodoFocusOut.lean'));
const output = requireLeanSuccess(invoke('AeneasTodoFocusOut', source), 'FocusOut actual source',
  'Checked original FocusOut and selected save/cancel mutation boundaries');
for (const [, claim] of source.matchAll(/^#print axioms (\w+)$/gm)) {
  assert(output.includes(`'AeneasTodoFocusOut.${claim}'`), 'missing axiom ledger for ' + claim);
}
const control = [
  'import AeneasTodoFocusOut',
  'open AeneasTodoFocusOut Aeneas.Std TodoMvcModel',
  'def testHooks : Hooks where',
  '  pickId := fun _ => .ok (some 3#u32)',
  '  closest := fun _ _ => .ok (some { raw := 17#u32 })',
  '  value := fun _ => .fail .panic',
  '  borrow := fun _ => .fail .undef',
  '  edit := fun _ _ _ => .fail .undef',
  '  apply := fun _ save => if save then .fail .undef else .ok ()',
].join('\n') + '\n';
const wrongRow = expected => [
  'example (app : App) (evt : js_dom.Event) :',
  '  let active := { app with editing := some 2#u32 }',
  '  withEditingField testHooks active evt (fun _ _ => .fail .undef) = ' + expected + ' := by',
  '  simp [withEditingField, testHooks]',
].join('\n') + '\n';
const finishClaim = (save, expected) => [
  'example (app : App) (element : js_dom.Element) :',
  `  finish testHooks app ${save} 2#u32 element = ${expected} := by`,
  save ? '  simp [finish, testHooks]' : '  simp [finish, testHooks, Aeneas.Std.uncurry]',
].join('\n') + '\n';
requireLeanSuccess(invoke('PositiveControls', control + wrongRow('.ok active') +
  finishClaim(true, '.fail .panic') + finishClaim(false, '(.ok { app with editing := none })') +
  '#eval IO.println "checked FocusOut refusal controls"\n'), 'positive FocusOut controls', 'checked FocusOut refusal controls');
for (const [name, claim] of Object.entries({
  WrongRowEntersEdit: wrongRow('.fail .undef'),
  CancelReadsValue: finishClaim(false, '.fail .panic'),
  SaveReordersValueError: finishClaim(true, '.fail .undef'),
})) {
  const diagnostic = requireKernelFalseClaim(invoke(name, control + claim + '  exact True.intro\n'), name);
  assert.deepEqual(diagnostic.match(/: error[^\n]*/g), [': error: Type mismatch']);
  assert.match(diagnostic, /expected to have type\s+False/);
  assert(!existsSync(join(out, name + '.olean')));
}

for (const [path, name] of [[shared, 'shared.mjs'], [legacy, 'legacy.mjs'],
  [host, 'dom-checked.mjs'], [scalar, 'scalar.mjs']]) {
  copyFileSync(path, join(out, name));
  assert.deepEqual(stamp(join(out, name)), stamp(path));
}
const load = name => import(pathToFileURL(join(out, name + '.mjs')));
const [checked, old, candidate] = await Promise.all(['dom-checked', 'legacy', 'shared'].map(load));
report.replay = compareFocusOut(checked, old.on_event, candidate.on_event);
report.objects = Object.fromEntries(['AeneasTodoFocusOut', 'PositiveControls'].map(name => [name, stamp(join(out, name + '.olean'))]));
report.complete = true;
record();
console.log('Checked exact FocusOut selection, save/cancel handoff, and live pre-edit order.');
