// Verify the unchanged functional Click prefix and the frozen live LLBC observations.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { copyFileSync, existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { requireKernelFalseClaim, requireLeanSuccess } from './lean_rejection.mjs';
import { compareClick } from './fixtures/aeneas_todo_click_replay.mjs';

assert.equal(process.argv.length, 10,
  'usage: node tools/aeneas_todo_click.mjs LEAN LEAN_PATH_FILE ORIGINAL_TODODOM LINKED_TODODOM LLBC PREFIX_REPORT LLBC_HANDOFF LEGACY_RECEIPT');
const [lean, imports, original, linked, llbc, prefixReport, handoffFile, legacyFile] =
  process.argv.slice(2).map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const fixture = name => join(root, 'tools/fixtures', name);
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-click-'));
console.log(out);
const read = path => readFileSync(path, 'utf8');
const json = path => JSON.parse(read(path));
function stamp(path) {
  const bytes = readFileSync(path);
  return { bytes: bytes.length, sha256: createHash('sha256').update(bytes).digest('hex') };
}
const save = (name, text) => writeFileSync(join(out, name), text);
const source = join(original, 'TodoDom.lean');
const linkedSource = join(linked, 'TodoDomLinked.lean');
const linkedObject = join(linked, 'TodoDomLinked.olean');
const upstreamManifest = join(original, 'input-manifest.json');
const upstreamAcceptance = join(original, 'accepted.json');
const accepted = json(upstreamAcceptance);
assert.equal(accepted.complete, true);
assert.equal(stamp(upstreamManifest).sha256, accepted.manifest);
assert.equal(stamp(source).sha256, accepted.generated);
assert.equal(json(upstreamManifest).input, stamp(llbc).sha256);
for (const name of ['on_event', 'click', '«matches»', 'target_id', 'apply', 'todo.remove', 'todo.clear_completed',
  'js_dom.Event.closest', 'js_dom.Element.id']) {
  const block = path => {
    const text = read(path);
    const label = '\ndef ' + name;
    const start = [label + ' (', label + '\n'].map(prefix => text.indexOf(prefix)).find(index => index >= 0);
    const end = text.indexOf('\n/--', start + 1);
    assert(start >= 0 && end > start, name);
    return text.slice(start, end);
  };
  assert.equal(block(source), block(linkedSource), name);
}
const prefix = json(prefixReport);
assert.equal(prefix.complete, true);
assert.deepEqual(prefix.artifacts, { lean: stamp(linkedSource), leanObject: stamp(linkedObject), llbc: stamp(llbc) });
const { path: rolesFile, ...roleStamp } = prefix.witness;
assert.deepEqual(stamp(rolesFile), roleStamp);
const { artifacts, ...roles } = json(rolesFile);
assert.deepEqual(artifacts, prefix.artifacts);
assert.deepEqual(roles.arms.find(arm => arm.tag === 2), {
  tag: 2, constructor: 'TodoMvcModel.Action.Click',
  role: { kind: 'direct', callee: 'TodoMvcModel.click', literal: null },
});

const handoff = json(handoffFile);
assert.deepEqual(handoff.fullAppLlbc, stamp(llbc));
const result = json(handoff.browserResults);
assert(result.passed && result.unchangedDuringRun);
const provenance = json(handoff.sourceProvenance);
const rust = ['browser-rust/todomvc/src/lib.rs', 'browser-rust/js-dom/src/lib.rs'];
assert.equal(provenance.extractedArtifact.sha256, stamp(llbc).sha256);
for (const path of rust) {
  assert.equal(provenance.unchangedVsProductionAd0[path], true);
  assert.equal(stamp(join(root, path)).sha256, provenance.componentHashes[path]);
}
const legacyReceipt = json(legacyFile);
const legacy = legacyReceipt.unaliased_legacy;
const scalar = legacyReceipt.artifact.find(file => file.path.endsWith('/scalar.mjs'));
const shared = handoff.generatedArtifacts['todo-dom.mjs'];
const webDist = join(dirname(handoff.browserResults), 'web/dist');
const host = join(webDist, 'dom-checked.mjs');
for (const { path, ...expected } of [legacy, scalar, shared, handoff.approvedBindings]) {
  assert.deepEqual(stamp(path), expected);
}
assert.deepEqual(stamp(join(webDist, 'todo-dom.mjs')), stamp(shared.path));
assert.deepEqual(stamp(host), handoff.hostModule);
assert.equal(legacyReceipt.artifact.find(file => file.path.endsWith('/dom-checked.mjs')).sha256, stamp(host).sha256);

const bindings = json(handoff.approvedBindings.path);
for (const [name, signature] of Object.entries({
  dom_closest: [['u32', 'text'], 'u32'], dom_get_id: [['u32'], 'u32'], dom_query: [['u32', 'text'], 'u32'],
})) {
  assert.deepEqual(bindings.imports[name], ['./dom-checked.mjs', name]);
  assert.deepEqual(bindings.host_signatures[name], signature);
}

const checks = ['AeneasTodoEventPrefix', 'AeneasTodoClick'];
const prefixDir = dirname(prefixReport);
const dependencies = ['AeneasDrainLayout', 'AeneasDrainWitness', 'AeneasVectorRemoveBinding',
  'CoreDispatchPrefix'].map(name => join(prefixDir, name + '.olean'));
const paths = [lean, imports, source, linkedSource, linkedObject, upstreamManifest, upstreamAcceptance, llbc,
  prefixReport, rolesFile, handoffFile, handoff.browserResults, handoff.sourceProvenance, legacyFile,
  handoff.approvedBindings.path, host, shared.path, legacy.path, scalar.path, fileURLToPath(import.meta.url),
  fixture('aeneas_todo_click_replay.mjs'), ...dependencies, ...rust.map(path => join(root, path)),
  ...checks.map(name => fixture(name + '.lean'))];
const report = {
  complete: false,
  scope: 'Exact functional Click classification through the clear/remove/apply handoff. Frozen LLBC and legacy live comparison stops before mutation or at the first query in apply(false). No Aeneas-generated JS.',
  inputs: paths.map(path => ({ path, ...stamp(path) })), kernel: [], nodeVersion: process.version,
};
const record = () => save('report.json', JSON.stringify(report, null, 2) + '\n');
const env = { ...process.env, LEAN_PATH: [out, linked, prefixDir, read(imports).trim()].join(delimiter) };
function invoke(name, contents) {
  const file = name + '.lean';
  save(file, contents);
  const args = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out, '-o', name + '.olean', file];
  const result = spawnSync(lean, args, { cwd: out, env, timeout: 30_000, encoding: 'utf8' });
  save(name + '.stdout', result.stdout ?? '');
  save(name + '.stderr', result.stderr ?? '');
  report.kernel.push({ name, args, status: result.status, signal: result.signal, error: result.error?.message });
  record();
  return result;
}
const completions = ['Checked the original Aeneas event conversion, dispatch, and nominal roles',
  'Checked original Click precedence and exact clear/remove/apply handoff'];
for (const [index, name] of checks.entries()) {
  const text = read(fixture(name + '.lean'));
  const output = requireLeanSuccess(invoke(name, text), name, completions[index]);
  for (const [, claim] of text.matchAll(/^#print axioms (\w+)$/gm)) {
    assert(output.includes(`'${name}.${claim}'`), 'missing axiom ledger for ' + claim);
  }
}
assert.deepEqual(json(join(out, 'dispatch-roles.json')), roles);
const control = [
  'import AeneasTodoClick',
  'open AeneasTodoClick Aeneas.Std TodoMvcModel',
  'def testHooks : Hooks where',
  '  matchesSelector := fun _ _ => .ok true',
  '  pickId := fun _ => .fail .panic',
  '  clear := fun model => .ok (false, model)',
  '  remove := fun _ _ => .fail .undef',
  '  render := fun _ save => if save then .fail .undef else .ok ()',
  'def testId (evt : js_dom.Event) :=',
  '  targetId (fun _ _ => .ok (some ({ raw := 1#u32 } : js_dom.Element))) (fun _ => .ok 0#u32) evt',
].join('\n') + '\n';
const clickClaim = expected => 'example (app : App) (evt : js_dom.Event) : runClick testHooks app evt = ' + expected +
  ' := by\n  simp [runClick, testHooks, Aeneas.Std.uncurry]\n';
const idClaim = expected => 'example (evt : js_dom.Event) : testId evt = ' + expected +
  ' := by\n  simp [testId, targetId]\n';
requireLeanSuccess(invoke('PositiveControls', control + clickClaim('.ok app') + idClaim('.ok none') +
  '#eval IO.println "checked Click controls"\n'), 'positive closed Click controls', 'checked Click controls');
const negativeClaims = {
  DestroyBeatsClear: clickClaim('.fail .panic'),
  ZeroBecomesPresent: idClaim('(.ok (some 0#u32))'),
};
for (const [name, claim] of Object.entries(negativeClaims)) {
  const diagnostic = requireKernelFalseClaim(invoke(name, control + claim + '  exact True.intro\n'), name);
  assert.deepEqual(diagnostic.match(/: error[^\n]*/g), [': error: Type mismatch']);
  assert.match(diagnostic, /expected to have type\s+False/);
  assert(!existsSync(join(out, name + '.olean')));
}

for (const [path, name] of [[shared.path, 'shared.mjs'], [legacy.path, 'legacy.mjs'],
  [host, 'dom-checked.mjs'], [scalar.path, 'scalar.mjs']]) {
  copyFileSync(path, join(out, name));
  assert.deepEqual(stamp(join(out, name)), stamp(path));
}
const load = name => import(pathToFileURL(join(out, name + '.mjs')));
const [checked, old, candidate] = await Promise.all(['dom-checked', 'legacy', 'shared'].map(load));
report.replay = compareClick(checked, old.on_event, candidate.on_event);
report.objects = Object.fromEntries([...checks, 'PositiveControls'].map(name => [name, stamp(join(out, name + '.olean'))]));
report.complete = true;
record();
console.log('Checked original Click precedence, rejected forged precedence and zero ID, and matched live LLBC history.');
