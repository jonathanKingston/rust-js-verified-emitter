// Check the owned copying loops in the retained TodoMVC source bundle.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { copyFileSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, join, resolve } from 'node:path';
import { requireKernelFalseClaim, requireLeanSuccess } from './lean_rejection.mjs';

assert.equal(process.argv.length, 7,
  'usage: aeneas_todo_owned_copy_loops.mjs LEAN LEAN_PATH_FILE CHECKED_PRELUDE MOUNT_IR FACTORED_CERTIFICATE');
const [lean, imports, checked, document, certificate] = process.argv.slice(2).map(path => resolve(path));
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-owned-copy-loops-'));
console.log(out);
const path = name => join(out, name);
const read = path => readFileSync(path, 'utf8');
const stamp = path => {
  const bytes = readFileSync(path);
  return {sha256: createHash('sha256').update(bytes).digest('hex'), bytes: bytes.length};
};
const report = {complete: false, scope: 'Conditional source equivalence for owned snapshot and view',
  inputs: Object.fromEntries([lean, document, certificate, join(checked, 'MountCallResolver.olean'),
    join(checked, 'MountFrozenPrograms.olean')].map(path => [path, stamp(path)])), checks: []};
const save = () => writeFileSync(path('report.json'), JSON.stringify(report, null, 2) + '\n');
function run(name, ledger) {
  const input = path(name + '.lean');
  const args = ['-j1', '-M8192', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
  if (ledger) args.push('-o', path(name + '.olean'));
  args.push(input);
  const result = spawnSync(lean, args, {
    encoding: 'utf8', timeout: 180000, maxBuffer: 16 * 1024 * 1024,
    env: {...process.env, LEAN_PATH: [out, checked, read(imports).trim()].join(delimiter)},
  });
  writeFileSync(path(name + '.stdout'), result.stdout ?? '');
  writeFileSync(path(name + '.stderr'), result.stderr ?? '');
  report.checks.push({name, args, source: stamp(input), status: result.status,
    signal: result.signal, error: result.error?.message});
  save();
  if (ledger) return requireLeanSuccess(result, name, ledger);
  return requireKernelFalseClaim(result, name);
}
function fixture(name, ledger) {
  copyFileSync(new URL('./fixtures/' + name + '.lean', import.meta.url), path(name + '.lean'));
  return run(name, ledger);
}
function pos(text, marker) {
  const index = text.indexOf(marker);
  assert(index >= 0, 'missing certificate marker ' + marker);
  return index;
}
function change(text, pattern, replacement) {
  const next = text.replace(pattern, replacement);
  assert.notEqual(next, text, 'missing expected certificate shape ' + pattern);
  return next;
}

const tree = JSON.parse(read(document)).private_aeneas_result;
assert.equal(tree.source_target.module_name, 'TodoDomLinked');
assert.equal(tree.source_target.pointer_bytes, 8);
assert.equal(tree.source_target.lean_pointer_bits, 64);
const source = read(certificate);
const start = pos(source, 'namespace AeneasCallsArtifact\n');
const options = source.slice(pos(source, 'set_option '), start);
const begin = options + 'open Aeneas Aeneas.Std AeneasScalar\nnamespace AeneasCallsArtifact\n';
const end = 'end AeneasCallsArtifact\n';

fixture('AeneasTodoOwnedCopyLoops', "'AeneasTodoOwnedCopyLoops.owned_view_step_classified'");
fixture('AeneasTodoRestoreReachableLoop', "'reachable_loop_encoding'");

const cases = [
  {
    index: 20, declaration: 'snapshot_loop', module: 'MountSnapshotOwnedSource',
    parameters: 'p0 p1 p2', state: 'alloc.vec.Vec TodoMvcModel.todo.SavedTask × U32', codec: 7,
    initial: '(p1,p2)', initialSafe: 'rank', modelLength: 'p0.tasks.val.length',
    rank: 'current.1.val.length ≤ current.2.val',
    model: 'p0', rows: 's0', cursor: 's1',
    unpack: 'rows, cursor',
    classify: 'owned_snapshot_step_classified width p0 dense rows cursor currentRank',
    assumptions: 'dense currentRank',
  },
  {
    index: 31, declaration: 'view_loop', module: 'MountViewOwnedSource',
    parameters: 'p0 p1 p2 p3', state: 'ViewState', codec: 11,
    initial: '(p0,p1,p2,p3)', initialSafe: '⟨dense,rank⟩', modelLength: 'current.1.tasks.val.length',
    rank: 'current.2.1.val.length ≤ current.2.2.1.val',
    model: 's0', rows: 's1', cursor: 's2',
    unpack: 'model, rows, cursor, active',
    classify: 'owned_view_step_classified width model rows cursor active currentRank.1 currentRank.2',
    assumptions: 'currentRank.1 currentRank.2',
  },
];
for (const loop of cases) {
  const {index, model, rows, cursor} = loop;
  assert.equal(tree.functions[index].name, 'TodoMvcModel.todo.' + loop.declaration);
  const declaration = source.slice(pos(source, 'theorem callee_eq' + index + ' '),
    pos(source, 'theorem callee_eq' + (index + 1) + ' '));
  const sourceStart = pos(declaration, 'theorem source_eq' + index + ' ');
  const originalStep = declaration.slice(0, sourceStart);
  function writeStep(name, text) {
    writeFileSync(path(name + '.lean'), 'import MountCallResolver\n' + begin + text +
      '#print axioms loopStep_eq' + index + '\n' + end);
  }
  const unbounded = 'MountUnboundedStep' + index;
  writeStep(unbounded, originalStep);
  const diagnostic = run(unbounded);
  assert.match(diagnostic, /\.length < 4294967295/);
  assert.match(diagnostic, /Result.fail Error.maximumSizeExceeded/);
  assert.match(diagnostic, /\.push/);

  const dense = loop.modelLength + ' ≤ U32.max';
  const bounded = 'MountBoundedStep' + index;
  const withPremises = change(originalStep, '∀ current,\n', '∀ current, ' + dense + ' →\n  ' + loop.rank + ' →\n');
  const withContext = change(withPremises, /^(  rintro [^\n]+)$/m, '$1 hDense hRows');
  writeStep(bounded, change(withContext, /^  scalar_finish \[([^\n]+)\]\n$/m, (_, tactics) => [
    '  by_cases within : ' + cursor + '.val < ' + model + '.tasks.val.length',
    '  · have fits : ' + rows + '.val.length < U32.max := hRows.trans_lt (within.trans_le hDense)',
    '    have exactFits : ' + rows + '.val.length < 4294967295 := by simpa only [U32.max_eq] using fits',
    '    scalar_finish [within,fits,exactFits,' + tactics + ']',
    '  · scalar_finish [within,' + tactics + ']',
    '',
  ].join('\n')));
  run(bounded, "'AeneasCallsArtifact.loopStep_eq" + index + "'");

  const oldSource = declaration.slice(sourceStart, pos(declaration, '  exact AeneasFunctionalLoops.loop_source '));
  const named = change(oldSource, 'theorem source_eq' + index + ' ', 'theorem source_eq' + index + '_owned ');
  const claim = change(named, /\((p[23]) : U32\) :\n/, '($1 : U32)\n' +
    '    (width : System.Platform.numBits = 64) (dense : p0.tasks.val.length ≤ U32.max)\n' +
    '    (rank : p1.val.length ≤ p2.val) :\n');
  const invariant = index === 20 ? loop.rank : dense + ' ∧ ' + loop.rank;
  writeFileSync(path(loop.module + '.lean'), [
    'import ' + bounded, 'import AeneasTodoRestoreReachableLoop', 'import AeneasTodoOwnedCopyLoops',
    begin.trimEnd(), 'open AeneasTodoOwnedCopyLoops', claim.trimEnd(),
    '  simp only [evalCalls, evalArguments, evalExpr]',
    '  refine reachable_loop_encoding (fun current : ' + loop.state + ' => ' + invariant + ')',
    '    loopState' + index + ' encodeRecord' + loop.codec + ' loopDecode' + index +
      ' loopDecode' + index + '_roundtrip loopDecode' + index + '_sound',
    '    (loopSource' + index + ' ' + loop.parameters + ') _ ?_ ?_ ' + loop.initial + ' ' + loop.initialSafe,
    '  · intro current currentRank',
    '    exact loopStep_eq' + index + ' ' + loop.parameters + ' current ' + loop.assumptions,
    '  · intro current currentRank',
    '    rcases current with ⟨' + loop.unpack + '⟩',
    '    exact ' + loop.classify,
    '#print axioms source_eq' + index + '_owned', end,
  ].join('\n'));
  run(loop.module, "'AeneasCallsArtifact.source_eq" + index + "_owned'");
}
const completed = fixture('AeneasTodoOwnedCopyEntrypoints', "'AeneasCallsArtifact.owned_view_from_empty'");
assert.match(completed, /'AeneasCallsArtifact\.owned_snapshot_from_empty'/);
report.complete = true;
save();
