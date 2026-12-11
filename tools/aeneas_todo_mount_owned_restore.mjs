// Check the frozen mount artifact's private restore loop and its only owned caller.
// This uses a stable Rust Snapshot. Live wire observations have separate proofs.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {copyFileSync, existsSync, mkdtempSync, readFileSync, realpathSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {basename, delimiter, dirname, join, resolve} from 'node:path';
import {planClosedReplay} from './aeneas_staged_replay.mjs';
import {requireKernelFalseClaim, requireLeanSuccess} from './lean_rejection.mjs';

assert.equal(process.argv.length, 6,
  'usage: aeneas_todo_mount_owned_restore.mjs LEAN CHECKED_RESOLVER MOUNT_CERTIFICATE MOUNT_JSON');
const [lean, resolver, certFile, jsonFile] = process.argv.slice(2).map(path => realpathSync(resolve(path)));
const module = basename(resolver, '.olean');
assert.match(module, /^[A-Za-z_][A-Za-z0-9_]*$/);
assert.equal(basename(resolver), module + '.olean');
const read = path => readFileSync(path, 'utf8');
const stamp = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const doc = JSON.parse(read(jsonFile)).private_aeneas_result;
assert.equal(doc.source_target.module_name, 'TodoDomLinked');
assert.equal(doc.source_target.pointer_bytes, 8);
assert.equal(doc.source_target.lean_pointer_bits, 64);
for (const [id, source] of [[0,'mount'], [1,'todo.restore'], [2,'todo.new_model'],
  [11,'todo.snapshot_version'], [12,'todo.restore_loop']]) {
  assert.equal(doc.functions[id].name, 'TodoMvcModel.' + source);
}

const options = 'set_option Aeneas.customDoElab false\nset_option maxRecDepth 32768\n' +
  'set_option maxHeartbeats 4000000\nopen Aeneas Aeneas.Std AeneasScalar\n';
const begin = options + 'namespace AeneasCallsArtifact\n';
const end = 'end AeneasCallsArtifact\n';
const plan = planClosedReplay(read(certFile), doc.functions.length, basename(jsonFile));
const body = name => plan.find(stage => stage.name === name).contents;
const claim = id => body('ReplaySource' + id);
const programs = body('ReplayPrograms');
let pinnedBodies = '';
for (const id of [1, 2, 11, 12]) {
  const declaration = programs.split('\n').find(line => line.startsWith('def program' + id + ' : Tree := '));
  assert(declaration, 'Missing frozen program ' + id);
  pinnedBodies += declaration.replace('def program' + id + ' : Tree := ',
    'theorem mount_frozen_restore_body' + id + ' : program' + id + ' = ') + ' := rfl\n';
}
function replaceOne(text, from, to) {
  assert.equal(text.split(from).length, 2, 'Unexpected frozen certificate format: ' + from);
  return text.replace(from, to);
}
function marker(text, value) {
  const index = text.indexOf(value);
  assert(index >= 0, 'Missing frozen certificate marker: ' + value);
  return index;
}
const restore = claim(12);
const stepOffset = marker(restore, 'theorem loopStep_eq12 ');
const sourceOffset = marker(restore, 'theorem source_eq12 ');
let step = restore.slice(stepOffset, sourceOffset);
step = replaceOne(step, ' : ∀ current,\n',
  ' : ∀ current : TodoMvcModel.todo.Model × (U32 × U32),\n    current.1.tasks.val.length < U32.max →\n');
step = replaceOne(step, '  rintro ⟨s0,⟨s1,s2⟩⟩\n  scalar_finish [',
  '  rintro ⟨s0,⟨s1,s2⟩⟩ fits\n' +
  '  have dense : s0.tasks.val.length < 4294967295 := by simpa only [U32.max_eq] using fits\n' +
  '  scalar_finish [fits,dense,');
let source = restore.slice(sourceOffset, marker(restore, '  exact AeneasFunctionalLoops.loop_source '));
source = replaceOne(source, 'theorem source_eq12 ', 'theorem mount_restore_owned_loop_source ');
source = replaceOne(source, '(p5 : U32) :\n',
  '(p5 : U32)\n    (rank : p3.tasks.val.length ≤ p5.val ∧ p5.val < U32.max) :\n');
source += [
  '  simp only [evalCalls, evalArguments, evalExpr]',
  '  refine reachable_loop_encoding',
  '    (fun current : TodoMvcModel.todo.Model × U32 × U32 =>',
  '      current.1.tasks.val.length ≤ current.2.2.val ∧ current.2.2.val < U32.max)',
  '    loopState12 encodeRecord1 loopDecode12 loopDecode12_roundtrip loopDecode12_sound',
  '    (loopSource12 p0 p1 p2 p3 p4 p5) _ ?_ ?_ (p3,p4,p5) rank',
  '  · intro current valid',
  '    exact loopStep_eq12 p0 p1 p2 p3 p4 p5 current (valid.1.trans_lt valid.2)',
  '  · intro current valid',
  '    rcases current with ⟨model, cursor, previous⟩',
  '    exact restore_owned_step_classified p0 model p1 cursor previous p2 valid.1 valid.2',
  '#print axioms mount_restore_owned_loop_source',
  '',
].join('\n');

const out = realpathSync(mkdtempSync(join(tmpdir(), 'aeneas-mount-owned-restore-')));
console.log(out);
const file = name => join(out, name + '.lean');
const leanPath = [out, dirname(resolver), process.env.LEAN_PATH].filter(Boolean).join(delimiter);
const checkedImports = ['TodoDomLinked', 'AeneasTodoRestoreOwnedRank', 'AeneasTodoRestoreReachableLoop']
  .map(name => {
    const found = leanPath.split(delimiter).map(dir => join(dir, name + '.olean')).find(path => existsSync(path));
    assert(found, 'Missing checked import ' + name);
    return realpathSync(found);
  });
const report = {complete: false, stableOwnedRestoreOnly: true, leanPath, inputs: Object.fromEntries(
  [lean, resolver, certFile, jsonFile, ...checkedImports].map(path => [path, stamp(path)])), steps: {}};
const save = () => writeFileSync(join(out, 'report.json'), JSON.stringify(report, null, 2) + '\n');
function run(name, ledgers) {
  const input = file(name), object = join(out, name + '.olean');
  assert(!existsSync(object));
  const args = ['-j1', '-M8192', '-DElab.async=false', '-DwarningAsError=true',
    '--root=' + out, '-o', object, input];
  const result = spawnSync(lean, args, {cwd: out, env: {...process.env, LEAN_PATH: leanPath},
    encoding: 'utf8', timeout: 180_000, maxBuffer: 16 * 1024 * 1024});
  report.steps[name] = {source: stamp(input), args, status: result.status, signal: result.signal,
    error: result.error?.message, object: existsSync(object) ? stamp(object) : null};
  writeFileSync(join(out, name + '.stdout'), result.stdout ?? '');
  writeFileSync(join(out, name + '.stderr'), result.stderr ?? '');
  save();
  if (ledgers) {
    for (const theorem of ledgers) requireLeanSuccess(result, name, "'AeneasCallsArtifact." + theorem + "' ");
    assert(existsSync(object), 'Missing checked object for ' + name);
  } else {
    assert(!existsSync(object), 'False claim produced an object');
    return requireKernelFalseClaim(result, name);
  }
}

const prelude = 'import ' + module + '\n';
writeFileSync(file('MountRestoreUnbounded'), prelude + begin + restore + end);
const unbounded = run('MountRestoreUnbounded');
assert.match(unbounded, /\.tasks\)\.length < 4294967295|\.tasks\)\.length[\s\S]*?< 4294967295/);
assert.match(unbounded, /Result\.fail Error\.maximumSizeExceeded/);

writeFileSync(file('MountRestoreOwnedSource'), prelude + 'import AeneasTodoRestoreOwnedRank\n' +
  'import AeneasTodoRestoreReachableLoop\n' + begin + pinnedBodies + restore.slice(0, stepOffset) +
  step + '#print axioms loopStep_eq12\n' + source + end);
run('MountRestoreOwnedSource', ['callee_eq12', 'loopDecode12_roundtrip', 'loopDecode12_sound',
  'loopStep_eq12', 'mount_restore_owned_loop_source']);
writeFileSync(file('MountRestoreScalarLeaves'), prelude + begin + claim(2) + claim(11) + end);
run('MountRestoreScalarLeaves', ['callee_eq2', 'source_eq2', 'callee_eq11', 'source_eq11']);
copyFileSync(new URL('./fixtures/AeneasMountOwnedRestoreCaller.lean', import.meta.url), file('AeneasMountOwnedRestoreCaller'));
run('AeneasMountOwnedRestoreCaller', ['mount_restore_loop_from_new_model', 'mount_restore_from_owned_snapshot']);

writeFileSync(file('MountRestoreWrongCursor'), 'import AeneasMountOwnedRestoreCaller\n' + begin + [
  'open TodoMvcModel',
  'theorem forged_restore_initializer (model : todo.Model) (nextId : U32)',
  '    (rows : alloc.vec.Vec todo.SavedTask) (initial : todo.new_model = .ok model) :',
  '    evalCalls calls [encodeRecord1 model, .uint nextId, encodeVector (.record 5) encodeRecord5 rows,',
  '      encodeRecord1 model, .uint 1#u32, .uint 0#u32] [] program12 =',
  '      (do return encodeRecord1 (← todo.restore_loop model nextId rows model 0#u32 0#u32)) := by',
  '  exact mount_restore_loop_from_new_model model nextId rows initial',
  end,
].join('\n'));
const forged = run('MountRestoreWrongCursor');
assert.match(forged, /type mismatch/i);
assert(forged.includes('mount_restore_loop_from_new_model'));
report.complete = true;
save();
