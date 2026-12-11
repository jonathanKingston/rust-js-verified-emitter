// Authenticate original title edit and certify its exact first-order role bytes.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, renameSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireKernelFalseClaim, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

assert.equal(process.argv.length, 7,
  'usage: node tools/aeneas_todo_live_edit.mjs LEAN LEAN_PATH_FILE LINKED_TODODOM LLBC REMOVAL_REPORT');
const [lean, imports, linked, llbc, previous] = process.argv.slice(2).map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-live-edit-'));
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
const removalPath = previousResult.witness.path;
const { path: _, ...trustedRemovalStamp } = previousResult.witness;
assert.deepEqual(stamp(removalPath), trustedRemovalStamp);
const removal = json(removalPath);
assert.equal(removal.format, 'aeneas-live-indexed-removal-v1');
assert.deepEqual(removal.artifacts, artifacts);

const report = {
  complete: false,
  scope: 'Exact owned title edit, no-write mismatch, and authenticated empty-title remove dependency. Live getter, setter, allocation/cleanup and failure order require the LLBC witness.',
  artifacts, checks: [], inputs: [lean, imports, previous, removalPath, target, fileURLToPath(import.meta.url)]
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
  proof: ['AeneasVectorRemoveBinding', 'AeneasDrainWitness', 'AeneasDrainLayout', 'AeneasLiveIndexedRemovalWitness',
    'AeneasVectorWriteback', 'AeneasCapturedIndex', 'AeneasLiveTitleEditWitness'],
  'tools/fixtures': ['AeneasTodoIndexedRemovalSource', 'AeneasTodoCapturedIndex', 'AeneasTodoLiveTitleEdit'],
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
      AeneasTodoCapturedIndex: 'Checked the captured index in the unchanged linked TodoMVC source',
      AeneasTodoLiveTitleEdit: 'Checked original title-edit writeback and the no-write mismatch continuation',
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
assert.equal(roles.format, 'aeneas-live-title-edit-v1');
assert.deepEqual(roles.layout, removal.layout);
assert.equal(roles.emptyRemove, removal.remove.declaration);
assert.equal(roles.vectorField, removal.vectorField);
assert.equal(roles.idField, removal.idField);
assert.equal(roles.cursorBits, 32);
assert.equal(roles.indexBits, 64);
// Mutate the actual retained body, preserving the term and binder structure
// outside the one operation under test. These are well-typed controls.
const linkedText = readFileSync(inputFiles.lean, 'utf8');
const bodyHeader = 'def todo.edit_loop.body\n';
const begin = linkedText.indexOf(bodyHeader);
const finish = linkedText.indexOf('\n/--', begin + bodyHeader.length);
assert(begin >= 0 && finish > begin);
const originalBody = linkedText.slice(begin, finish).trimEnd();
function definition(label, before, after) {
  const fresh = originalBody.replace(bodyHeader, `def ${label}\n`);
  if (before === undefined) return fresh;
  assert.equal(fresh.split(before).length, 2, label + ': expected one changed expression');
  return fresh.replace(before, after);
}
const mutants = {
  WrongTitleInput: ['.from title', '.from (toStr "different")',
    'title edit converter must use the original selected text'],
  OtherFieldChanged: ['{ task with title := s }', '{ task with title := s, done := false }',
    'writeback must preserve every other field of the indexed row'],
  MismatchWritesAnotherRow: ['index_mut_back task', 'index_mut_back { task with id := 0#u32 }',
    'title edit mismatch must consume the writeback with its original row'],
  WrongIncrement: ['i + 1#u32', 'i + 2#u32',
    'title edit mismatch must check the original cursor increment before the identity writeback'],
  WrongComparison: ['task.id = id', 'task.id ≠ id',
    'title edit requires the exact call to Eq'],
  WrongCursor: ['let i3 ← lift (UScalar.cast .Usize i)', 'let i3 ← lift (UScalar.cast .Usize 0#u32)',
    'registered mutable index appears outside the checked writeback'],
  DuplicateWriteback: ['ok (done (true, v, model.next_id, model.filter))',
    'ok (done (decide (0#usize < alloc.vec.Vec.len (index_mut_back task)), v, model.next_id, model.filter))',
    'writeback closure escapes or is used more than once'],
};
const controls = join(out, 'ActualTitleEditControls.lean');
writeFileSync(controls, [
  'import TodoDomLinked',
  'import AeneasLiveTitleEditWitness',
  'open Lean Meta Elab Command Aeneas Aeneas.Std Result ControlFlow Error TodoMvcModel',
  'set_option linter.unusedVariables false',
  'noncomputable section',
  definition('PositiveActualBody'),
  ...Object.entries(mutants).map(([label, [before, after]]) => definition(label, before, after)),
  'private def checkSite (decl : Name) : MetaM Unit :=',
  '  AeneasLiveTitleEditWitness.checkSite decl ``todo.Model ``todo.Task `tasks `id `title',
  '    ``TodoMvcModel.alloc.string.String.Insts.CoreConvertFromShared0Str.from',
  'private def reject (decl : Name) (expected : String) : MetaM Unit := do',
  '  let diagnostic ← try',
  '    checkSite decl',
  '    pure "accepted"',
  '  catch error => error.toMessageData.toString',
  '  unless diagnostic == expected do throwError "wrong refusal for {decl}: {diagnostic}"',
  'run_cmd liftTermElabM do',
  '  checkSite ``PositiveActualBody',
  ...Object.entries(mutants).map(([label, [,, reason]]) => `  reject \`\`${label} ${JSON.stringify(reason)}`),
  '  logInfo "Checked the copied source positive and seven exact title-edit refusals"',
  '',
].join('\n'));
requireLeanSuccess(invoke('ActualTitleEditControls', controls), 'title edit exact-source controls',
  'Checked the copied source positive and seven exact title-edit refusals');
report.refusedMutations = Object.keys(mutants);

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
    'import AeneasTodoLiveTitleEdit',
    'open AeneasTodoLiveTitleEdit',
    `def supplied : String × String × String := (${paths.map(include).join(', ')})`,
    `theorem exact_witness_parts : witnessParts ${JSON.stringify(stamps)} = supplied := by rfl`,
    '#print axioms exact_witness_parts',
    '',
  ].join('\n'));
  return invoke(name, file);
}
requireLeanSuccess(cert('ExactTitleEditWitnessBytes', parts), 'title edit exact witness byte proof',
  "'exact_witness_parts'");
const forged = join(out, 'forged-prefix.json-fragment');
const altered = fragments[0].toString().replace('"cursorBits":32', '"cursorBits":64');
assert.notEqual(altered, fragments[0].toString());
writeFileSync(forged, altered);
const diagnostic = requireKernelFalseClaim(cert('ForgedTitleCursorWidth', [forged, parts[1], parts[2]]),
  'title edit changed cursor width');
assert.deepEqual(diagnostic.match(/: error[^\n]*/g), [': error: Tactic `rfl` failed: The left-hand side']);
assert(!existsSync(join(out, 'ForgedTitleCursorWidth.olean')));
assert.deepEqual(Buffer.concat(parts.map(path => readFileSync(path))), document);
assert.deepEqual(readFileSync(candidate), document);
assert.deepEqual(inputStamps(), artifacts);
const output = join(out, 'title-edit-witness.json');
renameSync(candidate, output);
report.fragments = parts.map(stamp);
report.witness = { path: output, ...stamp(output) };
report.complete = true;
save();
console.log('Checked first-order title edit, paired source mutations, and exact witness bytes.');
