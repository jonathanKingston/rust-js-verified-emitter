// Focused verification for extracted Vec::push and the independent runtime overlay.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { bindBorrowedText } from './aeneas_borrowed_text_externals.mjs';
import { mutateProgramCertificate, withoutSourceProofs } from './aeneas_certificate.mjs';
import { requireClosedCompletion } from './aeneas_completion.mjs';
import { requireKernelFalseClaim, requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 7, 'usage: aeneas_vector_append.mjs STAGE BUNDLE LEAN BASE_EMITTER CANDIDATE_EMITTER CHECKER OVERLAY_RECEIPT');
const [stage, bundle, lean, baseline, emitter, checker, overlay] = args.map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-vector-append-check-'));
console.log(out);
const lake = join(bundle, 'backends/lean/.lake');
const packages = readdirSync(join(lake, 'packages')).sort()
  .map(name => join(lake, 'packages', name, '.lake/build/lib/lean')).filter(existsSync);
const env = {
  ...process.env,
  LEAN_PATH: [out, stage, join(lake, 'build/lib/lean'), ...packages, process.env.LEAN_PATH].filter(Boolean).join(':'),
};
const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
const exporter = ['-DwarningAsError=true', '--run', join(root, 'proof/RunAeneasScalar.lean')];
const receipt = { complete: false, commands: [] };
const sha = file => createHash('sha256').update(readFileSync(file)).digest('hex');
const save = () => writeFileSync(join(out, 'report.json'), JSON.stringify(receipt, null, 2) + '\n');

function invoke(label, command, argv, input, cwd = out) {
  const result = spawnSync(command, argv, {
    cwd, env, input, encoding: 'utf8', timeout: 120_000, maxBuffer: 16 * 1024 * 1024,
  });
  for (const stream of ['stdout', 'stderr'])
    writeFileSync(join(out, label + '.' + stream), result[stream] ?? '');
  receipt.commands.push({ label, command, argv, status: result.status, signal: result.signal, error: result.error?.message });
  save();
  return result;
}
function run(...args) {
  const result = invoke(...args);
  requireProcessSuccess(result, args[0]);
  return result.stdout;
}
function extract(module, namespace, source, split = false) {
  const llbc = join(out, module + '.llbc');
  const dest = split ? join(out, module) : out;
  if (split) mkdirSync(dest);
  run(module + '-charon', join(bundle, 'charon'), [
    'rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
    '--dest-file=' + llbc, '--', '--crate-name=' + module.toLowerCase(), '--crate-type=lib',
    '--edition=2024', '-C', 'overflow-checks=on', source,
  ]);
  run(module + '-aeneas', join(bundle, 'aeneas'), [
    '-backend', 'lean', llbc, '-dest', dest, '-namespace', namespace, ...(split ? ['-split-files'] : []),
  ]);
  const result = { rust: sha(source), llbc: sha(llbc) };
  if (split) {
    const template = join(dest, 'FunsExternal_Template.lean');
    writeFileSync(join(dest, 'FunsExternal.lean'), bindBorrowedText(readFileSync(template, 'utf8')));
    result.template = sha(template);
  }
  for (const section of split ? ['Types', 'FunsExternal', 'Funs'] : [module]) {
    const file = join(dest, section + '.lean');
    run(module + '-' + section + '-kernel', lean, [...kernel, '-o', join(dest, section + '.olean'), file]);
    result[section] = sha(file);
  }
  return result;
}
function exportArgs(module, names, stem, modes) {
  return [...exporter, module, names.join(','), join(out, stem + '.json'), join(out, stem + '.lean'),
    stem + '.json', '--closed-calls', ...modes];
}
function refused(result, diagnostic, marker, stem, suffixes) {
  assert.equal(result.stderr, marker + diagnostic + '\n');
  requireLeanRejection({ ...result, stderr: result.stderr.slice(marker.length) }, stem, diagnostic);
  assert.equal(result.stdout, '');
  for (const suffix of suffixes) assert(!existsSync(join(out, stem + suffix)));
}

receipt.revision = run('commit', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();
receipt.overlay = JSON.parse(readFileSync(overlay, 'utf8'));
assert.equal(receipt.overlay.aeneasSource, receipt.revision);
assert.equal(receipt.overlay.candidate, '8ff84d271e136c8c001b649dacaad792f6d50953');
receipt.tools = Object.fromEntries(Object.entries({
  charon: join(bundle, 'charon'), aeneas: join(bundle, 'aeneas'), baseline, emitter, checker, lean,
  exporter: join(stage, 'ExportAeneasScalar.olean'), model: join(stage, 'AeneasVectorAppend.olean'),
}).map(([name, path]) => [name, sha(path)]));
receipt.fixture = extract('Append', 'AppendSource', join(root, 'tools/fixtures/aeneas-vector-append.rs'));
const names = ['append_two', 'append_flag', 'append_record'];
const roots = names.map(name => 'AppendSource.' + name);
const nominalCall = 'expected monomorphic direct functional call: Aeneas.Std.alloc.vec.Vec.push';
const vectorMode = ['--vector-append'];
const ext = 'uncaught exception: ';
refused(invoke('without-opt-in', lean, exportArgs('Append', [roots[0]], 'legacy', ['--borrowed-text'])),
  nominalCall, ext, 'legacy', ['.json', '.lean']);
refused(invoke('external-vector', lean, exportArgs('Append', ['AppendSource.append_external'], 'external', vectorMode)),
  'functional vector parameters require a separate decoder', ext, 'external', ['.json', '.lean']);
run('vector-export', lean, exportArgs('Append', roots, 'vector', vectorMode));
const document = join(out, 'vector.json');
const certificate = join(out, 'vector.lean');
const original = readFileSync(document, 'utf8');
const proof = readFileSync(certificate, 'utf8');
const checked = invoke('source-and-bytes', lean, [...kernel, certificate]);
requireClosedCompletion(checked, proof, 'Owned append whole source and bytes', names.length);
const standard = new Set(['propext', 'Classical.choice', 'Quot.sound']);
for (const [, axioms] of checked.stdout.matchAll(/depends on axioms: \[([^\]]*)\]/g))
  assert(axioms.split(',').every(axiom => standard.has(axiom.trim())), axioms);

const altered = mutateProgramCertificate(proof, 0, '(.param 1)', '(.param 0)', '["param",1]', '["param",0]');
const wrongSource = JSON.parse(original);
assert.deepEqual(wrongSource.functions[0].body[3], ['vector_append', 'u32', ['local', 0], ['param', 1]]);
wrongSource.functions[0].body[3][3] = ['param', 0];
try {
  writeFileSync(document, JSON.stringify(wrongSource));
  requireKernelFalseClaim(invoke('stale-bytes', lean, [...kernel, certificate]), 'stale append bytes');
  writeFileSync(certificate, withoutSourceProofs(altered));
  requireClosedCompletion(invoke('coherent-bytes', lean, [...kernel, certificate]),
    withoutSourceProofs(altered), 'Coherent typed append mutation', names.length, 'callee-only');
  writeFileSync(certificate, altered);
  const wrongClaim = requireKernelFalseClaim(invoke('wrong-source', lean, [...kernel, certificate]),
    'append repeats the first argument');
  assert.match(wrongClaim, /^⊢ p0\.bv = p1\.bv$/m);
  assert.match(wrongClaim, /^'AeneasCallsArtifact\.json_matches' depends on axioms:/m);
} finally {
  writeFileSync(document, original);
  writeFileSync(certificate, proof);
}

const manifest = join(out, 'manifest.json');
writeFileSync(manifest, JSON.stringify({
  roots, exports: names.map((name, i) => ({ name, function: i })), boundary: 'checked_rust_scalars',
}));
const cliRefusal = 'scalar unit refused: ';
refused(invoke('baseline-runtime', baseline, ['aeneas', document, manifest, join(out, 'baseline.mjs')]),
  'unsupported Aeneas result/effect node', cliRefusal, 'baseline', ['.mjs', '.d.mts']);
const wrongTag = JSON.parse(original);
wrongTag.functions[0].body[3][1] = 'bool';
const taggedDocument = join(out, 'wrong-tag.json');
writeFileSync(taggedDocument, JSON.stringify(wrongTag));
refused(invoke('typed-append-check', emitter, ['aeneas', taggedDocument, manifest, join(out, 'wrong-tag.mjs')]),
  'functional vector append type mismatch', cliRefusal, 'wrong-tag', ['.mjs', '.d.mts']);

const module = join(out, 'vector.mjs');
run('candidate-oxc', emitter, ['aeneas', document, manifest, module]);
const functions = await import(pathToFileURL(module).href);
const declarations = join(out, 'vector.d.mts');
assert.match(readFileSync(declarations, 'utf8'), /append_two\(p0: number, p1: number\): Array<number>/);
assert.match(readFileSync(declarations, 'utf8'), /append_flag\(p0: boolean\): Array<boolean>/);
const rows = [[0, 0, 0], [0, 0xffffffff, 3], [0, 3, 0xffffffff], [0, 77, 77],
  [1, true], [1, false], [2, 0xffffffff, false], [2, 9, true], [2, 0, false]];
const input = rows.map(row => row.join(' ')).join('\n') + '\n';
const native = join(out, 'native');
run('native-build', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_vector_append_native.rs'), '-o', native], undefined, root);
const nativeRows = run('native', native, [], input).trimEnd().split('\n').map(JSON.parse);
const coreRows = run('candidate-core', checker, ['aeneas', document, manifest], input).trimEnd().split('\n').map(JSON.parse);
assert.deepEqual(coreRows, nativeRows);
assert.deepEqual(rows.map(([id, ...args]) => functions[names[id]](...args)), nativeRows);
const detached = functions.append_record(9, true);
detached[0].id = 99;
detached.push({ id: 1, active: false });
assert.deepEqual(functions.append_record(9, true), [{ id: 9, active: true }]);

receipt.todo = extract('Todo', 'TodoCoreModel', join(root, 'src/todo.rs'), true);
const add = invoke('actual-add', lean, exportArgs('Todo.Funs', ['TodoCoreModel.add'], 'actual-add',
  ['--borrowed-text', ...vectorMode]));
refused(add, 'public product signatures are outside current admission', ext, 'actual-add', ['.json', '.lean']);
Object.assign(receipt, {
  complete: true, nativeCoreOxcRows: rows.length, sourceCalleeByteLedgers: 7, detachedReturnControls: 1,
  exactFixtureAndRuntimeRefusals: 4, staleAndCoherentSourceRefusals: 2, actualAddRefusal: add.stderr.trimEnd(),
  document: sha(document), certificate: sha(certificate), javascript: sha(module), declarations: sha(declarations),
});
save();
console.log('Aeneas Vec::push source and candidate runtime controls passed');
