// Generate the trusted replay input for the standalone set-all target adapter.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtempSync, readFileSync, renameSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

assert.equal(process.argv.length, 7,
  'usage: node tools/aeneas_todo_live_set_all.mjs LEAN LEAN_PATH_FILE LINKED_TODODOM LLBC CAPTURED_INDEX_RECEIPT');
const [lean, imports, linked, llbc, previous] = process.argv.slice(2).map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-live-set-all-'));
console.log(out);
const json = path => JSON.parse(readFileSync(path, 'utf8'));
function stamp(path) {
  const content = readFileSync(path);
  return { sha256: createHash('sha256').update(content).digest('hex'), bytes: content.length };
}
const receipt = json(previous);
assert.equal(receipt.complete, true);
const artifacts = { lean: join(linked, 'TodoDomLinked.lean'), leanObject: join(linked, 'TodoDomLinked.olean'), llbc };
const inputStamps = () => Object.fromEntries(Object.entries(artifacts).map(([label, path]) => [label, stamp(path)]));
const inputs = inputStamps();
for (const [label, path] of Object.entries(artifacts)) {
  assert.equal(inputs[label].sha256, receipt.inputs.find(input => input.path === path)?.sha256);
}
const report = { complete: false, prior: stamp(previous), artifacts: inputs, checks: [] };
const save = () => writeFileSync(join(out, 'report.json'), JSON.stringify(report, null, 2) + '\n');
const env = { ...process.env, LEAN_PATH: [out, linked, dirname(previous), readFileSync(imports, 'utf8').trim()].join(delimiter) };
function check(name, source, expected) {
  const args = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out,
    '-o', name + '.olean', join(out, name + '.lean')];
  const result = spawnSync(lean, args, { cwd: out, env, timeout: 30_000, encoding: 'utf8' });
  writeFileSync(join(out, name + '.stdout'), result.stdout ?? '');
  writeFileSync(join(out, name + '.stderr'), result.stderr ?? '');
  report.checks.push({ name, source: stamp(source), status: result.status, signal: result.signal, error: result.error?.message });
  save();
  if (expected) requireLeanSuccess(result, name, expected);
  else requireProcessSuccess(result, name);
  return result;
}
const proofs = {
  'proof': ['AeneasVectorRemoveBinding', 'AeneasDrainWitness', 'AeneasDrainLayout', 'AeneasLiveSetAllWitness'],
  'tools/fixtures': ['AeneasTodoCapturedIndex', 'AeneasTodoLiveSetAll', 'AeneasTodoSetAllRoleControls'],
};
for (const [dir, names] of Object.entries(proofs)) {
  for (const name of names) {
    const path = join(root, dir, name + '.lean');
    writeFileSync(join(out, name + '.lean'), readFileSync(path));
    const expected = {
      AeneasTodoLiveSetAll: 'Checked the set-all entry and its live Model layout',
      AeneasTodoSetAllRoleControls: 'Refused five stale Set All source roles',
    }[name];
    const result = check(name, path, expected);
    if (name === 'AeneasTodoLiveSetAll') {
      for (const claim of ['source_eq', 'full_width_cursor', 'bounds_before_index']) {
        assert(result.stdout.includes(`'AeneasTodoLiveSetAll.${claim}' depends on axioms`));
      }
    }
  }
}

const roles = json(join(out, 'roles.json'));
const candidate = join(out, 'set-all-candidate.json');
writeFileSync(candidate, JSON.stringify({ ...roles, artifacts: inputs }) + '\n');
const stamps = JSON.stringify(inputs);
const document = readFileSync(candidate);
const stampStart = Buffer.byteLength(JSON.stringify(roles)) - 1 + Buffer.byteLength(',"artifacts":');
const stampEnd = stampStart + Buffer.byteLength(stamps);
const parts = [document.subarray(0, stampStart), document.subarray(stampStart, stampEnd), document.subarray(stampEnd)];
const paths = parts.map((part, index) => {
  const path = join(out, `part-${index}.json-fragment`);
  writeFileSync(path, part);
  return path;
});
// Check each exact fragment in Lean without normalizing a long String append
// in its kernel. This binary check binds the checked fragments to the output.
const include = path => `include_str ${JSON.stringify(path)}`;
const certificate = join(out, 'SetAllWitnessBytes.lean');
writeFileSync(certificate, [
  'import AeneasTodoLiveSetAll',
  'open AeneasTodoLiveSetAll',
  `def suppliedParts : String × String × String := (${paths.map(include).join(', ')})`,
  'theorem witness_parts_match :',
  `  witnessParts ${JSON.stringify(stamps)} = suppliedParts := by rfl`,
  'theorem witness_matches :',
  `  witnessDocument ${JSON.stringify(stamps)} = joinParts suppliedParts :=`,
  '  congrArg joinParts witness_parts_match',
  '#print axioms witness_matches',
  '',
].join('\n'));
check('SetAllWitnessBytes', certificate, "'witness_matches'");
assert.deepEqual(Buffer.concat(paths.map(path => readFileSync(path))), document);
assert.deepEqual(readFileSync(candidate), document);
assert.deepEqual(inputStamps(), inputs);
const output = join(out, 'set-all-witness.json');
renameSync(candidate, output);
report.fragments = paths.map(stamp);
report.witness = stamp(output);
report.complete = true;
save();
console.log('Checked the original Set All call chain, first-order writeback and exact role bytes.');
