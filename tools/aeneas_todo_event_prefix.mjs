// Regenerate event-prefix roles from checked Aeneas source and exact original LLBC.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireKernelFalseClaim, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

assert.equal(process.argv.length, 7,
  'usage: node tools/aeneas_todo_event_prefix.mjs LEAN LEAN_PATH_FILE ORIGINAL_TODODOM LINKED_TODODOM LLBC');
const [lean, imports, original, linked, llbc] = process.argv.slice(2).map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-event-prefix-'));
console.log(out);
const read = path => readFileSync(path, 'utf8');
const json = path => JSON.parse(read(path));
function stamp(path) {
  const content = readFileSync(path);
  return { sha256: createHash('sha256').update(content).digest('hex'), bytes: content.length };
}
const files = { lean: join(linked, 'TodoDomLinked.lean'), leanObject: join(linked, 'TodoDomLinked.olean'), llbc };
const artifacts = Object.fromEntries(Object.entries(files).map(([label, path]) => [label, stamp(path)]));
const target = json(join(linked, 'source-target.json'));
assert.equal(target.module_name, 'TodoDomLinked');
assert.equal(target.pointer_bytes, 8);
assert.deepEqual(artifacts.lean, { sha256: target.lean_sha256, bytes: target.lean_bytes });
assert.deepEqual(artifacts.llbc, { sha256: target.llbc_sha256, bytes: target.llbc_bytes });
const accepted = json(join(original, 'accepted.json'));
assert.equal(accepted.complete, true);
const retained = join(original, 'TodoDom.lean');
assert.equal(stamp(retained).sha256, accepted.generated);
const module = read(files.lean);
const originalText = read(retained);
for (const name of ['def js_dom.Event.from_host', 'inductive Action',
  'def Action.Insts.CoreConvertTryFromU32Tuple.try_from', 'def on_event']) {
  const block = source => {
    const start = source.indexOf('\n' + name);
    const end = source.indexOf('\n/--', start + 1);
    assert(start >= 0 && end > start);
    return source.slice(start, end);
  };
  assert.equal(block(module), block(originalText), name);
}
const checks = [];
const report = { complete: false, artifacts, scope: 'Exact functional and LLBC dispatch prefix; selected handler bodies require independent checking', checks };
const save = () => writeFileSync(join(out, 'report.json'), JSON.stringify(report, null, 2) + '\n');
const env = { ...process.env, LEAN_PATH: [out, linked, read(imports).trim()].join(delimiter) };
function invoke(name, source, dest = out) {
  writeFileSync(join(dest, name + '.lean'), source);
  const args = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + dest,
    '-o', name + '.olean', name + '.lean'];
  const result = spawnSync(lean, args, { cwd: dest, env, timeout: 30_000, encoding: 'utf8' });
  writeFileSync(join(dest, name + '.stdout'), result.stdout ?? '');
  writeFileSync(join(dest, name + '.stderr'), result.stderr ?? '');
  checks.push({ name, status: result.status, signal: result.signal, error: result.error?.message });
  save();
  return result;
}
const inputs = ['AeneasVectorRemoveBinding', 'AeneasDrainWitness', 'AeneasDrainLayout', 'CoreDispatchPrefix'];
for (const name of inputs) requireProcessSuccess(invoke(name, read(join(root, 'proof', name + '.lean'))), name);
const fixture = join(root, 'tools/fixtures/AeneasTodoEventPrefix.lean');
const source = read(fixture);
const proofs = requireLeanSuccess(invoke('AeneasTodoEventPrefix', source), 'actual Aeneas event prefix',
  'Checked the original Aeneas event conversion, dispatch, and nominal roles');
for (const [, claim] of source.matchAll(/^#print axioms (\w+)$/gm)) assert(proofs.includes(`'AeneasTodoEventPrefix.${claim}'`));
const negatives = {
  WrongCallee: ['.Click => click app event', '.Click => change app event'],
  WrongFocusFlag: ['finish_edit app event true', 'finish_edit app event false'],
  UnknownDispatch: ['| _ => none', '| _ => some .Submit'],
};
for (const [name, [before, after]] of Object.entries(negatives)) {
  const mutant = source.replace(before, after);
  assert.notEqual(mutant, source);
  const dest = join(out, name);
  mkdirSync(dest);
  requireKernelFalseClaim(invoke(name, mutant, dest), name);
  assert(!existsSync(join(dest, name + '.olean')));
}
const witness = join(out, 'event-prefix-witness.json');
writeFileSync(witness, JSON.stringify({ ...json(join(out, 'dispatch-roles.json')), artifacts }) + '\n');
report.inputFiles = [lean, imports, retained, fixture, ...Object.values(files),
  ...inputs.map(name => join(root, 'proof', name + '.lean'))].map(path => ({ path, ...stamp(path) }));
report.witness = { path: witness, ...stamp(witness) };
report.complete = true;
save();
console.log('Checked exact Aeneas event routing, unknown-action no-op, and three semantic refusals.');
