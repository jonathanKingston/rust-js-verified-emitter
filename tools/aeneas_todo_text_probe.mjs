// Bounded local probe. The Todo application and the extracted text fixture are separate inputs.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { requireClosedCompletion } from './aeneas_completion.mjs';
import {
  requireAeneasExporterRejection, requireKernelFalseClaim, requireLeanSuccess, requireProcessSuccess,
} from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 5, 'usage: aeneas_todo_text_probe.mjs STAGE BUNDLE LEAN EMITTER CHECKER');
const [stage, bundle, lean, emitter, checker] = args.map(file => resolve(file));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-text-'));
console.log(out);
const library = join(bundle, 'backends/lean/.lake');
const dependencies = readdirSync(join(library, 'packages')).sort()
  .map(name => join(library, 'packages', name, '.lake/build/lib/lean'))
  .filter(path => existsSync(path));
const env = {
  ...process.env,
  LEAN_PATH: [out, stage, join(library, 'build/lib/lean'), ...dependencies].join(':'),
};
const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
const todo = join(root, 'src/todo.rs');
const fixture = join(root, 'tools/fixtures/aeneas-borrowed-text.rs');
const report = { complete: false, commands: [] };
const sha = path => createHash('sha256').update(readFileSync(path)).digest('hex');

function save() {
  writeFileSync(join(out, 'report.json'), JSON.stringify(report, null, 2) + '\n');
}

function invoke(label, command, argv, { input, cwd = out } = {}) {
  const result = spawnSync(command, argv, {
    cwd, env, input, encoding: 'utf8', maxBuffer: 16 * 1024 * 1024, timeout: 120_000,
  });
  for (const stream of ['stdout', 'stderr'])
    writeFileSync(join(out, label + '.' + stream), result[stream] ?? '');
  report.commands.push({
    label, command, argv, cwd, status: result.status, signal: result.signal, error: result.error?.message,
  });
  save();
  return result;
}

function run(...args) {
  const result = invoke(...args);
  requireProcessSuccess(result, args[0]);
  return result.stdout;
}

function translate(module, namespace, source) {
  const llbc = join(out, module + '.llbc');
  const generated = join(out, module + '.lean');
  run(module + '-charon', join(bundle, 'charon'), [
    'rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
    '--dest-file=' + llbc, '--', '--crate-name=' + module.toLowerCase(), '--crate-type=lib',
    '--edition=2024', '-C', 'overflow-checks=on', source,
  ]);
  run(module + '-aeneas', join(bundle, 'aeneas'), ['-backend', 'lean', llbc, '-dest', out, '-namespace', namespace]);
  run(module + '-source', lean, [...kernel, '-o', join(out, module + '.olean'), generated]);
  return { rust: sha(source), llbc: sha(llbc), lean: sha(generated) };
}

const driver = join(root, 'proof/RunAeneasScalar.lean');
const exporter = ['-DwarningAsError=true', '--run', driver];
function request(module, declaration, stem) {
  return [module, declaration, join(out, stem + '.json'), join(out, stem + '.lean'), stem + '.json', '--closed-calls'];
}
function requireMissingOutputs(request) {
  for (const file of request.slice(2, 4))
    assert(!existsSync(file), 'refused exporter wrote ' + basename(file));
}
const nominal = 'unsupported or erased nominal functional type: Aeneas.Std.Str';
const noUnfolding = 'source has no unfolding theorem';
const opaque = [
  'core.str.Str.trim', 'core.str.Str.is_empty', 'alloc.string.String.Insts.CoreConvertFromShared0Str.from',
];
const probe = join(root, 'tools/fixtures/AeneasBorrowedTextProbe.lean');
report.revision = run('git-head', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();
report.inputs = Object.fromEntries(Object.entries({
  probe, lean, charon: join(bundle, 'charon'), aeneas: join(bundle, 'aeneas'), emitter, checker,
  exporter: join(stage, 'ExportAeneasScalar.olean'),
}).map(([name, path]) => [name, sha(path)]));
report.todo = translate('Todo', 'TodoCoreModel', todo);
const add = request('Todo', 'TodoCoreModel.add', 'add');
requireMissingOutputs(add);
const refusal = invoke('add', lean, [...exporter, ...add]);
requireAeneasExporterRejection(refusal, 'unchanged TodoCoreModel.add', {
  kind: 'erased-nominal', declaration: 'Aeneas.Std.Str',
});
assert.equal(refusal.stdout, '');
requireMissingOutputs(add);
report.firstRefusal = refusal.stderr.trimEnd();

const proofFile = join(out, basename(probe));
writeFileSync(proofFile, readFileSync(probe));
const proof = invoke('text-representation', lean, [...kernel, proofFile]);
requireLeanSuccess(proof, 'borrowed text representation', 'TODO TEXT SOURCE CHECK COMPLETE');
const standardAxioms = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const ledgers = new Map([...proof.stdout.matchAll(/^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$/gm)]
  .map(([, name, axioms]) => [name, axioms?.split(',').map(axiom => axiom.trim()) ?? []]));
for (const name of ['pinnedStrRepresentation', 'pinnedStrCanContainByteFF']) {
  assert(ledgers.has(name), 'missing representation theorem ' + name);
  assert(ledgers.get(name).every(axiom => standardAxioms.has(axiom)), 'unexpected representation axiom');
}
assert(ledgers.has('TodoCoreModel.add'), 'missing actual add dependency ledger');
assert.deepEqual(
  ledgers.get('TodoCoreModel.add').filter(axiom => !standardAxioms.has(axiom)).sort(),
  opaque.map(name => 'TodoCoreModel.' + name).sort(),
  'actual add must expose exactly these opaque string dependencies',
);
report.actualAddOpaqueDependencies = opaque;

report.fixture = translate('Text', 'TextSource', fixture);
const isolated = [
  ...['ignore_str', 'trim_literal', 'empty_literal', 'make_owned'].map(name => [name, nominal]),
  ...opaque.map(name => [name, noUnfolding]),
  ['set_value', 'public product signatures are outside current admission'],
];
const control = request('Text', 'TextSource.control', 'control');
const refused = isolated.map(([name], index) => request('Text', 'TextSource.' + name, 'refused-' + index));
for (const candidate of refused) requireMissingOutputs(candidate);
const requests = join(out, 'text-requests.json');
const responses = join(out, 'text-responses.json');
writeFileSync(requests, JSON.stringify([control, ...refused]));
assert.equal(run('text-exports', lean, [...exporter, '--batch', 'Text', requests, responses]), '');
assert.deepEqual(JSON.parse(readFileSync(responses, 'utf8')), [
  { exit_code: 0, error: '' },
  ...isolated.map(([, error]) => ({ exit_code: 1, error })),
]);
for (const candidate of refused) requireMissingOutputs(candidate);
report.isolatedRefusals = Object.fromEntries(isolated);

const [, , document, certificate] = control;
const original = readFileSync(document, 'utf8');
const proofText = readFileSync(certificate, 'utf8');
const checked = invoke('control-source-bytes', lean, [...kernel, certificate]);
requireClosedCompletion(checked, proofText, 'fresh scalar control', 1);
for (const axioms of checked.stdout.matchAll(/depends on axioms: \[([^\]]*)\]/g))
  assert(axioms[1].split(',').every(axiom => standardAxioms.has(axiom.trim())));
try {
  assert.equal(original.split('["literal",17]').length, 2);
  writeFileSync(document, original.replace('["literal",17]', '["literal",18]'));
  requireKernelFalseClaim(invoke('control-stale-bytes', lean, [...kernel, certificate]), 'coherent input, stale bytes');
} finally {
  writeFileSync(document, original);
}

function manifest(name, callee) {
  const file = join(out, name + '-manifest.json');
  writeFileSync(file, JSON.stringify({
    roots: [callee], exports: [{ name, function: 0 }], boundary: 'checked_rust_scalars',
  }));
  return file;
}

async function evaluate(frontend, source, name, callee, input) {
  const config = manifest(name, callee);
  const js = join(out, name + '.mjs');
  run(name + '-emit', emitter, [frontend, source, config, js]);
  const core = run(name + '-core', checker, [frontend, source, config], { input })
    .trimEnd().split('\n').map(line => JSON.parse(line));
  const module = await import(pathToFileURL(js).href);
  const declarations = join(out, name + '.d.mts');
  report[name] = { javascript: sha(js), declarations: sha(declarations), core };
  return module[name];
}

const native = join(out, 'native');
run('native-build', 'rustc', [
  '--edition=2024', '-C', 'overflow-checks=on', join(root, 'tools/aeneas_todo_text_probe_native.rs'), '-o', native,
], { cwd: root });
const expected = run('native', native, []).trimEnd().split('\n');
assert.deepEqual(expected, ['9', '17', 'fresh text', '8 native Todo add cases passed']);

const scalar = await evaluate('aeneas', document, 'control', 'TextSource.control', '0 false\n0 true\n');
assert.deepEqual([scalar(false), scalar(true)], expected.slice(0, 2).map(Number));
assert.deepEqual(report.control.core, [scalar(false), scalar(true)]);
assert.throws(() => scalar(1), TypeError);
Object.assign(report.control, { document: sha(document), certificate: sha(certificate) });
const owned = await evaluate('llbc', join(out, 'Text.llbc'), 'make_owned', 'make_owned', '0\n');
assert.deepEqual(report.make_owned.core, [expected[2]]);
assert.equal(owned(), expected[2]);
assert.equal(readFileSync(join(out, 'make_owned.d.mts'), 'utf8'), 'export function make_owned(): string;\n');
assert.equal('\u0085'.trim(), '\u0085');
assert.equal('\uFEFF'.trim(), '');

Object.assign(report, {
  complete: true, nativeTodoRows: 8, nativeCoreOxcRows: { aeneasScalar: 2, llbcOwnedText: 1 },
  controlSourceClaims: 3, staleByteRefusals: 1,
});
save();
console.log('Todo text preflight complete');
