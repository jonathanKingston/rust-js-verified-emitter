// Checked private functional results and a separately extracted public observation.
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
import { requireKernelFalseClaim, requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 5, 'usage: aeneas_private_product.mjs STAGE BUNDLE LEAN EMITTER CHECKER');
const [stage, bundle, lean, emitter, checker] = args.map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-private-product-check-'));
console.log(out);
const lake = join(bundle, 'backends/lean/.lake');
const packages = readdirSync(join(lake, 'packages')).sort()
  .map(name => join(lake, 'packages', name, '.lake/build/lib/lean')).filter(existsSync);
const env = {
  ...process.env,
  LEAN_PATH: [out, stage, join(lake, 'build/lib/lean'), ...packages, process.env.LEAN_PATH].filter(Boolean).join(':'),
};
const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
const standard = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const exporter = ['-DwarningAsError=true', '--run', join(root, 'proof/RunAeneasScalar.lean')];
const receipt = { complete: false, commands: [] };
const sha = path => createHash('sha256').update(readFileSync(path)).digest('hex');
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
function onlyStandardAxioms(stdout) {
  for (const [, axioms] of stdout.matchAll(/depends on axioms: \[([^\]]*)\]/g))
    assert(axioms.split(',').every(axiom => standard.has(axiom.trim())), axioms);
}

function extract(module, namespace, source, text = false) {
  const llbc = join(out, module + '.llbc');
  const generated = join(out, module + '.lean');
  run(module + '-charon', join(bundle, 'charon'), [
    'rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
    '--dest-file=' + llbc, '--', '--crate-name=' + module.toLowerCase(), '--crate-type=lib',
    '--edition=2024', '-C', 'overflow-checks=on', source,
  ]);
  run(module + '-aeneas', join(bundle, 'aeneas'), ['-backend', 'lean', llbc, '-dest', out, '-namespace', namespace]);
  const hashes = { rust: sha(source), llbc: sha(llbc), generated: sha(generated) };
  if (text) {
    const original = readFileSync(generated, 'utf8');
    writeFileSync(join(out, module + '.Unbound.lean'), original);
    writeFileSync(generated, bindBorrowedText(original));
    hashes.bound = sha(generated);
  }
  run(module + '-kernel', lean, [...kernel, '-o', join(out, module + '.olean'), generated]);
  return hashes;
}
function exportArgs(module, names, stem, modes) {
  return [...exporter, module, names.join(','), join(out, stem + '.json'), join(out, stem + '.lean'),
    stem + '.json', '--closed-calls', ...modes];
}
function refusedExport(label, module, names, stem, modes, diagnostic) {
  const result = invoke(label, lean, exportArgs(module, names, stem, modes));
  const marker = 'uncaught exception: ';
  assert.equal(result.stderr, marker + diagnostic + '\n');
  requireLeanRejection({ ...result, stderr: result.stderr.slice(marker.length) }, label, diagnostic);
  assert.equal(result.stdout, '');
  assert(!existsSync(join(out, stem + '.json')) && !existsSync(join(out, stem + '.lean')));
  return result.stderr.trimEnd();
}
function checkClosed(stem, count, mode = 'whole') {
  const certificate = join(out, stem + '.lean');
  const result = invoke(stem + '-proof-' + mode, lean, [...kernel, certificate]);
  requireClosedCompletion(result, readFileSync(certificate, 'utf8'), stem, count, mode);
  onlyStandardAxioms(result.stdout);
}

receipt.revision = run('commit', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();
receipt.tools = Object.fromEntries(Object.entries({
  lean, charon: join(bundle, 'charon'), aeneas: join(bundle, 'aeneas'), emitter, checker,
  exporter: join(stage, 'ExportAeneasScalar.olean'),
}).map(([name, file]) => [name, sha(file)]));
receipt.fixture = extract('Mutation', 'MutationSource', join(root, 'tools/fixtures/aeneas-private-product.rs'));
const evidence = ['--private-product-results'];
const publicProduct = 'public product signatures are outside current admission';
const vectorDecoder = 'functional vector parameters require a separate decoder';
const enumDecoder = 'functional enum parameters require a separate decoder';
const adjust = 'MutationSource.adjust';
refusedExport('ordinary-product', 'Mutation', [adjust], 'refused-product', [], publicProduct);
refusedExport('product-input', 'Mutation', ['MutationSource.product_parameter'], 'refused-input', evidence, publicProduct);
refusedExport('vector-input', 'Mutation', ['MutationSource.adjust_vector'], 'refused-vector', evidence, vectorDecoder);
refusedExport('enum-input', 'Mutation', ['MutationSource.adjust_enum'], 'refused-enum', evidence, enumDecoder);

run('private-export', lean, exportArgs('Mutation', [adjust, 'MutationSource.overwrite_and_add'], 'private', evidence));
const document = join(out, 'private.json');
const certificate = join(out, 'private.lean');
const original = readFileSync(document, 'utf8');
const proof = readFileSync(certificate, 'utf8');
const parsed = JSON.parse(original);
assert.deepEqual(Object.keys(parsed), ['private_aeneas_result']);
assert.deepEqual(parsed.private_aeneas_result.functions[0].result, { record: 1 });
assert.deepEqual(parsed.private_aeneas_result.records[1].fields, [
  { name: 'fst', ty: 'bool' }, { name: 'snd', ty: { record: 0 } },
]);
checkClosed('private', 2);

const wrong = structuredClone(parsed);
const changed = wrong.private_aeneas_result.functions[0].body[2][1][2][1][2];
assert.deepEqual(changed, [['param', 1]]);
changed[0] = ['field', 0, 0, ['param', 0]];
const altered = mutateProgramCertificate(proof, 0, '(.param 1)', '(.field 0 0 (.param 0))',
  '["param",1]', '["field",0,0,["param",0]]');
try {
  writeFileSync(document, JSON.stringify(wrong.private_aeneas_result));
  requireKernelFalseClaim(invoke('missing-envelope-bytes', lean, [...kernel, certificate]), 'missing private envelope');
  writeFileSync(document, JSON.stringify(wrong));
  requireKernelFalseClaim(invoke('stale-snapshot-bytes', lean, [...kernel, certificate]), 'stale snapshot bytes');
  writeFileSync(certificate, withoutSourceProofs(altered));
  checkClosed('private', 2, 'callee-only');
  writeFileSync(certificate, altered);
  const failure = requireKernelFalseClaim(invoke('wrong-snapshot-source', lean, [...kernel, certificate]),
    'wrong returned snapshot');
  assert.match(failure, /⊢ \(if p2 = true then Result\.ok [^\n]*Value\.uint p0\.value/);
  assert.match(failure, /^\s+if p2 = true then Result\.ok [^\n]*Value\.uint p1\b/m);
  assert.match(failure, /^'AeneasCallsArtifact\.json_matches' depends on axioms:/m);
} finally {
  writeFileSync(document, original);
  writeFileSync(certificate, proof);
}

function manifest(stem, name, source) {
  const file = join(out, stem + '-manifest.json');
  writeFileSync(file, JSON.stringify({
    roots: [source], exports: [{ name, function: 0 }], boundary: 'checked_rust_scalars',
  }));
  return file;
}
const privateConfig = manifest('private', 'adjust', adjust);
const escaped = join(out, 'escaped.mjs');
for (const [label, tool, output] of [['emit', emitter, [escaped]], ['check', checker, []]]) {
  const result = invoke(label + '-private-envelope', tool, ['aeneas', document, privateConfig, ...output]);
  requireLeanRejection(result, 'public ' + label, 'unknown field \x60private_aeneas_result\x60');
  assert.equal(result.stdout, '');
}
assert(!existsSync(escaped) && !existsSync(join(out, 'escaped.d.mts')));

const failureProof = join(out, 'FailureControl.lean');
writeFileSync(failureProof, readFileSync(join(root, 'tools/fixtures/AeneasPrivateProductFailure.lean')));
const checkedFailure = invoke('source-overflow', lean, [...kernel, failureProof]);
requireLeanSuccess(checkedFailure, 'Extracted overwrite overflow', "'source_overflow_has_no_returned_snapshot' ");
onlyStandardAxioms(checkedFailure.stdout);

const observe = 'observe_adjust';
const facadeRoot = 'MutationSource.' + observe;
run('facade-export', lean, exportArgs('Mutation', [facadeRoot], 'facade', []));
checkClosed('facade', 2);
const facade = join(out, 'facade.json');
assert.deepEqual(JSON.parse(readFileSync(facade, 'utf8')).functions.map(fn => fn.name), [facadeRoot, adjust]);
const facadeConfig = manifest('facade', observe, facadeRoot);
const javascript = join(out, 'facade.mjs');
run('public-oxc', emitter, ['aeneas', facade, facadeConfig, javascript]);
const declarations = join(out, 'facade.d.mts');
assert.match(readFileSync(declarations, 'utf8'),
  /^export function observe_adjust\(p0: number, p1: number, p2: boolean\): \$Record0;$/m);
const module = await import(pathToFileURL(javascript));
const rows = [[0, 1, false], [0, 1, true], [0xffffffff, 0, true], [0xffffffff, 0, false], [19, 19, true]];
const input = rows.map(row => [0, ...row].join(' ')).join('\n') + '\n';
const native = join(out, 'native');
run('native-build', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_private_product_native.rs'), '-o', native], undefined, root);
const values = text => text.trimEnd().split('\n').map(JSON.parse);
const nativeValues = values(run('native-observation', native, [], input));
assert.deepEqual(nativeValues, [
  { changed: false, value: 0 }, { changed: true, value: 1 }, { changed: true, value: 0 },
  { changed: false, value: 0xffffffff }, { changed: true, value: 19 },
]);
assert.deepEqual(values(run('public-core', checker, ['aeneas', facade, facadeConfig], input)), nativeValues);
assert.deepEqual(rows.map(row => module[observe](...row)), nativeValues);
const detached = module[observe](0, 1, true);
detached.value = 99;
assert.deepEqual(module[observe](0, 1, true), { changed: true, value: 1 });
receipt.nativeFailure = JSON.parse(run('native-write-before-overflow', native, ['--write-before-failure']));
assert.deepEqual(receipt.nativeFailure, { failed: true, value: 0xffffffff });

receipt.todo = extract('Todo', 'TodoCoreModel', join(root, 'src/todo.rs'), true);
const add = ['TodoCoreModel.add'];
const appModes = ['--borrowed-text', '--vector-append'];
receipt.publicAdd = refusedExport('actual-public-product', 'Todo', add, 'refused-add', appModes, publicProduct);
receipt.privateAdd = refusedExport('actual-private-vector', 'Todo', add, 'refused-private-add', [...appModes, ...evidence], vectorDecoder);
Object.assign(receipt, {
  complete: true, nativeCoreOxcRows: rows.length, checkedWholeLedgers: 10, refusedEvidenceConsumerCount: 2,
  privateDocument: sha(document), privateCertificate: sha(certificate), publicDocument: sha(facade), javascript: sha(javascript),
});
save();
console.log('Aeneas private product proof and checked public observation passed');
