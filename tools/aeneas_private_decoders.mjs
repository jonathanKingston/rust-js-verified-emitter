// Fresh extraction and checked refusal controls for private parameter decoders.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { bindBorrowedText } from './aeneas_borrowed_text_externals.mjs';
import { withoutSourceProofs } from './aeneas_certificate.mjs';
import { requireClosedCompletion } from './aeneas_completion.mjs';
import { requireEnumCompletion } from './aeneas_enum_checks.mjs';
import { requireKernelFalseClaim, requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 5, 'usage: aeneas_private_decoders.mjs STAGE BUNDLE LEAN EMITTER CHECKER');
const [stage, bundle, lean, emitter, checker] = args.map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-private-decoders-check-'));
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
const sha = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const receipt = { complete: false, commands: [] };
const save = () => writeFileSync(join(out, 'report.json'), JSON.stringify(receipt, null, 2) + '\n');

function invoke(label, command, argv) {
  const result = spawnSync(command, argv, {
    cwd: out, env, encoding: 'utf8', timeout: 120_000, maxBuffer: 16 * 1024 * 1024,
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
function ledgers(stdout, names) {
  const standard = new Set(['propext', 'Classical.choice', 'Quot.sound']);
  for (const name of names) {
    const prefix = "'" + name + "' ";
    const rows = stdout.split('\n').filter(line => line.startsWith(prefix));
    assert.equal(rows.length, 1, 'missing or duplicate ledger for ' + name);
    const axioms = /depends on axioms: \[([^\]]*)\]$/.exec(rows[0]);
    if (axioms) assert(axioms[1].split(',').every(axiom => standard.has(axiom.trim())), rows[0]);
    else assert.equal(rows[0], prefix + 'does not depend on any axioms');
  }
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
    const unbound = readFileSync(generated, 'utf8');
    writeFileSync(join(out, module + '.Unbound.lean'), unbound);
    writeFileSync(generated, bindBorrowedText(unbound));
    hashes.bound = sha(generated);
  }
  run(module + '-kernel', lean, [...kernel, '-o', join(out, module + '.olean'), generated]);
  return hashes;
}
function exportArgs(module, names, stem, modes) {
  return [...exporter, module, names.join(','), join(out, stem + '.json'), join(out, stem + '.lean'),
    stem + '.json', '--closed-calls', ...modes];
}
function refuse(label, module, names, modes, diagnostic) {
  const result = invoke(label, lean, exportArgs(module, names, label, modes));
  const marker = 'uncaught exception: ';
  assert.equal(result.stderr, marker + diagnostic + '\n');
  requireLeanRejection({ ...result, stderr: result.stderr.slice(marker.length) }, label, diagnostic);
  assert.equal(result.stdout, '');
  assert(!existsSync(join(out, label + '.json')) && !existsSync(join(out, label + '.lean')));
}
function checkFixture(name, names) {
  const file = join(out, name + '.lean');
  writeFileSync(file, readFileSync(join(root, 'tools/fixtures/' + name + '.lean')));
  const result = invoke(name, lean, [...kernel, file]);
  requireLeanSuccess(result, name, "'" + names.at(-1) + "' ");
  ledgers(result.stdout, names);
}

receipt.revision = run('revision', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();
receipt.tools = Object.fromEntries(Object.entries({
  lean, charon: join(bundle, 'charon'), aeneas: join(bundle, 'aeneas'), emitter, checker,
  exporter: join(stage, 'ExportAeneasScalar.olean'), decoders: join(stage, 'AeneasPrivateDecoders.olean'),
}).map(([name, file]) => [name, sha(file)]));
receipt.proofInputs = Object.fromEntries(['AeneasPrivateDecoders', 'ExportAeneasScalar']
  .map(name => [name, sha(join(root, 'proof', name + '.lean'))]));
receipt.fixtures = {};
const proofOnly = '--private-product-results';
const vectors = '--private-vector-parameters';
const enums = '--private-enum-parameters';
for (const config of [
  {
    kind: 'Vector', namespace: 'PrivateVectorsSource', flag: vectors, fixture: 'vectors',
    decoders: ['decodePrivateVectorU32', 'decodePrivateVectorRecord1'],
    refusals: ['wrong_vector_element_tag', 'wrong_scalar_width', 'missing_nominal_field',
      'wrong_nominal_element', 'bad_vector_refuses_at_callee'],
  },
  {
    kind: 'Enum', namespace: 'PrivateEnumsSource', flag: enums, fixture: 'enums',
    decoders: ['decodePrivateEnum0'],
    refusals: ['nominal_enum_guard', 'no_ordinal_fallback', 'adjacent_wide_tag_is_rejected',
      'exact_wide_tag', 'exact_maximum_tag', 'bad_enum_refuses_at_callee'],
  },
]) {
  const { kind, namespace, flag, fixture, decoders, refusals } = config;
  const module = namespace.replace(/Source$/, '');
  const names = ['preserve', 'set_ready'].map(name => namespace + '.' + name);
  const stem = kind + 'Evidence';
  const document = join(out, stem + '.json');
  const certificate = join(out, stem + '.lean');
  receipt.fixtures[fixture] = extract(module, namespace, join(root, 'tools/fixtures', 'aeneas-private-' + fixture + '.rs'));
  refuse(fixture + '-disabled', module, names, [proofOnly],
    'functional ' + kind.toLowerCase() + ' parameters require a separate decoder');
  refuse(fixture + '-without-private-envelope', module, names, [flag],
    'private ' + kind.toLowerCase() + ' parameters require --private-product-results');
  run(fixture + '-export', lean, exportArgs(module, names, stem, [proofOnly, flag]));
  const bytes = readFileSync(document, 'utf8');
  const proof = readFileSync(certificate, 'utf8');
  const parsed = JSON.parse(bytes);
  assert.deepEqual(Object.keys(parsed), ['private_aeneas_result']);
  const parsedUnit = parsed.private_aeneas_result;
  const whole = invoke(fixture + '-whole', lean, [...kernel, '-o', join(out, stem + '.olean'), certificate]);
  if (kind === 'Enum') {
    assert.deepEqual(parsedUnit.enums.map(layout => layout.discriminants), [[7, 2147483649, 4294967295]]);
    requireEnumCompletion(whole, proof, parsedUnit, fixture);
  } else {
    requireClosedCompletion(whole, proof, fixture, names.length);
  }
  ledgers(whole.stdout, decoders.flatMap(name =>
    ['_roundtrip', '_sound'].map(suffix => 'AeneasCallsArtifact.' + name + suffix)));
  checkFixture('AeneasPrivate' + kind + 'Refusals', refusals);
  receipt.fixtures[fixture].document = sha(document);
  receipt.fixtures[fixture].certificate = sha(certificate);

  const manifest = join(out, fixture + '-manifest.json');
  writeFileSync(manifest, JSON.stringify({
    roots: [names[0]], exports: [{ name: 'preserve', function: 0 }], boundary: 'checked_rust_scalars',
  }));
  const escaped = join(out, fixture + '-escaped.mjs');
  for (const [label, tool, outputs] of [['emit', emitter, [escaped]], ['check', checker, []]]) {
    const result = invoke(fixture + '-public-' + label, tool, ['aeneas', document, manifest, ...outputs]);
    requireLeanRejection(result, 'public ' + label, 'unknown field \x60private_aeneas_result\x60');
    assert.equal(result.stdout, '');
  }
  assert(!existsSync(escaped) && !existsSync(join(out, fixture + '-escaped.d.mts')));

  if (kind === 'Enum') {
    const wrong = structuredClone(parsed);
    wrong.private_aeneas_result.enums[0].discriminants[0] = 8;
    try {
      writeFileSync(document, JSON.stringify(wrong));
      const stale = requireKernelFalseClaim(invoke('enum-stale-bytes', lean, [...kernel, certificate]), 'stale enum bytes');
      assert.match(stale, /\(toString 7\)\.toList/);
      assert.match(stale, /json_matches' depends on axioms: \[[^\]]*\bsorryAx\b/);
      ledgers(stale, ['AeneasCallsArtifact.source_eq0', 'AeneasCallsArtifact.source_eq1']);
    } finally {
      writeFileSync(document, bytes);
    }
    const firstRow = '[(U32.ofNatCore 7 (by decide), _root_.PrivateEnumsSource.Mode.Idle)';
    assert.equal(proof.split(firstRow).length, 2);
    const forged = join(out, 'EnumWrongTable.lean');
    writeFileSync(forged, proof.replace(firstRow, firstRow.replace(' 7 ', ' 8 ')));
    const mismatch = invoke('enum-wrong-table', lean, [...kernel, forged]);
    const diagnostic = requireKernelFalseClaim(mismatch, 'wrong observed discriminant in decoder table');
    assert.match(diagnostic, /case Idle/);
    assert.match(diagnostic, /U32\.ofNatCore 8 decodePrivateEnum0Table/);
    ledgers(mismatch.stdout, ['AeneasCallsArtifact.enum_observe0_0', 'AeneasCallsArtifact.json_matches']);
  }
}
checkFixture('AeneasPrivateVectorLimit',
  ['private_append_agrees_below_dense_limit', 'private_append_can_disagree_at_dense_limit']);

receipt.todo = extract('Todo', 'TodoCoreModel', join(root, 'src/todo.rs'), true);
const add = ['TodoCoreModel.add'];
const appModes = ['--borrowed-text', '--vector-append'];
refuse('todo-public', 'Todo', add, appModes, 'public product signatures are outside current admission');
refuse('todo-private', 'Todo', add, [...appModes, proofOnly], 'functional vector parameters require a separate decoder');
refuse('todo-vector-only', 'Todo', add, [...appModes, proofOnly, vectors], 'functional enum parameters require a separate decoder');
const todo = 'TodoBoth';
run('todo-both-export', lean, exportArgs('Todo', add, todo, [...appModes, proofOnly, vectors, enums]));
const todoCertificate = join(out, todo + '.lean');
const todoProof = readFileSync(todoCertificate, 'utf8');
const todoDocument = join(out, todo + '.json');
const todoUnit = JSON.parse(readFileSync(todoDocument, 'utf8')).private_aeneas_result;
receipt.todo.document = sha(todoDocument);
receipt.todo.certificate = sha(todoCertificate);
const whole = invoke('todo-both-whole', lean, [...kernel, todoCertificate]);
receipt.todo.wholeStatus = whole.status;
if (whole.status === 0) {
  requireEnumCompletion(whole, todoProof, todoUnit, 'unchanged add');
} else {
  const diagnostic = requireLeanRejection(whole, 'unchanged add source equality');
  assert.match(diagnostic, /⊢/);
  assert.match(diagnostic, /tasks\)\.length < 4294967295/);
  assert.match(diagnostic, /Result\.fail Error\.maximumSizeExceeded/);
  assert.match(diagnostic, /p0\.tasks\.push/);
  assert.match(diagnostic, /source_eq0' depends on axioms: \[[^\]]*\bsorryAx\b/);
  const calleeOnly = join(out, 'TodoCalleeAndBytes.lean');
  const partial = withoutSourceProofs(todoProof);
  writeFileSync(calleeOnly, partial);
  const checked = invoke('todo-callees-and-bytes', lean,
    [...kernel, '-o', join(out, 'TodoCalleeAndBytes.olean'), calleeOnly]);
  requireEnumCompletion(checked, partial, todoUnit, 'unchanged add callees and bytes', 'callee-only');
  receipt.todo.calleesAndBytesStatus = checked.status;
  checkFixture('AeneasPrivateTodoBound',
    ['todo_add_source_below_dense_limit', 'todo_add_disagrees_at_dense_limit']);
  receipt.todo.boundedSource = 'Model.tasks.len < U32.max';
}
receipt.complete = true;
save();
console.log('Private decoder fixture and admission checks passed. Unchanged add whole-proof status ' + receipt.todo.wholeStatus);
