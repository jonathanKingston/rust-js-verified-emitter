// Replay the original first-order remove/clear source and certify the exact role bytes.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, renameSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireKernelFalseClaim, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

assert.equal(process.argv.length, 7,
  'usage: node tools/aeneas_todo_live_removal.mjs LEAN LEAN_PATH_FILE LINKED_TODODOM LLBC EVENT_PREFIX_REPORT');
const [lean, imports, linked, llbc, previous] = process.argv.slice(2).map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-live-removal-'));
console.log(out);
const json = path => JSON.parse(readFileSync(path, 'utf8'));
function stamp(path) {
  const bytes = readFileSync(path);
  return { sha256: createHash('sha256').update(bytes).digest('hex'), bytes: bytes.length };
}
const target = join(linked, 'source-target.json');
const inputFiles = { lean: join(linked, 'TodoDomLinked.lean'), leanObject: join(linked, 'TodoDomLinked.olean'), llbc };
const inputStamps = () => Object.fromEntries(Object.entries(inputFiles).map(([label, path]) => [label, stamp(path)]));
const artifacts = inputStamps();
const origin = json(target);
assert.equal(origin.module_name, 'TodoDomLinked');
assert.equal(origin.pointer_bytes, 8);
assert.equal(origin.lean_pointer_bits, 64);
assert.deepEqual(artifacts.lean, { sha256: origin.lean_sha256, bytes: origin.lean_bytes });
assert.deepEqual(artifacts.llbc, { sha256: origin.llbc_sha256, bytes: origin.llbc_bytes });
const previousResult = json(previous);
assert.equal(previousResult.complete, true);
assert.deepEqual(artifacts, previousResult.artifacts);

const report = {
  complete: false,
  scope: 'Exact first-order functional remove and clear for the retained source. Vec::remove is still opaque; live JavaScript order requires the LLBC witness.',
  artifacts, checks: [], inputs: [lean, imports, previous, target, fileURLToPath(import.meta.url)]
    .map(path => ({ path, ...stamp(path) })),
};
const save = () => writeFileSync(join(out, 'report.json'), JSON.stringify(report, null, 2) + '\n');
const env = { ...process.env, LEAN_PATH: [out, linked, readFileSync(imports, 'utf8').trim()].join(delimiter) };
function invoke(name, source) {
  const args = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out,
    '-o', name + '.olean', source];
  const result = spawnSync(lean, args, { cwd: out, env, timeout: 30_000, encoding: 'utf8' });
  writeFileSync(join(out, name + '.stdout'), result.stdout ?? '');
  writeFileSync(join(out, name + '.stderr'), result.stderr ?? '');
  report.checks.push({ name, args, source: stamp(source), status: result.status, signal: result.signal,
    error: result.error?.message });
  save();
  return result;
}
const proofs = {
  proof: ['AeneasVectorRemoveBinding', 'AeneasDrainWitness', 'AeneasDrainLayout', 'AeneasLiveIndexedRemovalWitness'],
  'tools/fixtures': ['AeneasTodoIndexedRemovalSource', 'AeneasTodoIndexedRemovalControls'],
};
for (const [dir, names] of Object.entries(proofs)) {
  for (const name of names) {
    const path = join(root, dir, name + '.lean');
    const source = readFileSync(path, 'utf8');
    const input = join(out, name + '.lean');
    writeFileSync(input, source);
    report.inputs.push({ path, ...stamp(path) });
    const result = invoke(name, input);
    const completion = {
      AeneasTodoIndexedRemovalSource: 'Checked exact first-order Task removal and same-cursor clear roles',
      AeneasTodoIndexedRemovalControls: 'Accepted exact synthetic site and refused seven forged removal roles',
    }[name];
    if (!completion) {
      requireProcessSuccess(result, name);
      continue;
    }
    const output = requireLeanSuccess(result, name, completion);
    for (const [, theorem] of source.matchAll(/^#print axioms (\w+)$/gm)) {
      assert(output.includes(`'${name}.${theorem}' depends on axioms`));
    }
  }
}

const roles = json(join(out, 'roles.json'));
assert.equal(roles.cursorBits, 32);
assert.equal(roles.indexBits, 64);
const originalRole = JSON.stringify(roles);
const stamps = JSON.stringify(artifacts);
const candidate = join(out, 'candidate.json');
writeFileSync(candidate, JSON.stringify({ ...roles, artifacts }) + '\n');
const document = readFileSync(candidate);
const start = Buffer.byteLength(originalRole) - 1 + Buffer.byteLength(',"artifacts":');
const end = start + Buffer.byteLength(stamps);
const fragments = [document.subarray(0, start), document.subarray(start, end), document.subarray(end)];
const parts = fragments.map((bytes, index) => {
  const path = join(out, `part-${index}.json-fragment`);
  writeFileSync(path, bytes);
  return path;
});
// Reuse the scalar byte certificate pattern and avoid large kernel
// normalization by checking fragments rather than a long String append.
function cert(name, paths) {
  const include = path => `include_str ${JSON.stringify(path)}`;
  const file = join(out, name + '.lean');
  writeFileSync(file, [
    'import AeneasTodoIndexedRemovalSource',
    'open AeneasTodoIndexedRemovalSource',
    `def supplied : String × String × String := (${paths.map(include).join(', ')})`,
    `theorem exact_witness_parts : witnessParts ${JSON.stringify(stamps)} = supplied := by rfl`,
    '#print axioms exact_witness_parts',
    '',
  ].join('\n'));
  return invoke(name, file);
}
requireLeanSuccess(cert('ExactRemovalWitnessBytes', parts), 'indexed removal exact witness byte proof',
  "'exact_witness_parts'");
const forged = join(out, 'forged-prefix.json-fragment');
const altered = fragments[0].toString().replace('"cursorBits":32', '"cursorBits":64');
assert.notEqual(altered, fragments[0].toString());
writeFileSync(forged, altered);
const diagnostic = requireKernelFalseClaim(cert('ForgedRemovalCursorWidth', [forged, parts[1], parts[2]]),
  'indexed removal changed cursor width');
assert.deepEqual(diagnostic.match(/: error[^\n]*/g), [': error: Tactic `rfl` failed: The left-hand side']);
assert(!existsSync(join(out, 'ForgedRemovalCursorWidth.olean')));
assert.deepEqual(Buffer.concat(parts.map(path => readFileSync(path))), document);
assert.deepEqual(readFileSync(candidate), document);
assert.deepEqual(inputStamps(), artifacts);
const output = join(out, 'indexed-removal-witness.json');
renameSync(candidate, output);
report.fragments = parts.map(stamp);
report.witness = { path: output, ...stamp(output) };
report.complete = true;
save();
console.log('Checked first-order remove and clear equations and exact removal witness bytes.');
