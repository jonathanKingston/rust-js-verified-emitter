// Reproduce the checked private Option<Record> fragment from genuine Rust.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { mutateProgramCertificate, withoutSourceProofs } from './aeneas_certificate.mjs';
import { requireClosedCompletion } from './aeneas_completion.mjs';
import { requireKernelFalseClaim, requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 5, 'usage: aeneas_private_optional_record.mjs STAGE BUNDLE LEAN EMITTER CHECKER');
const [stage, bundle, lean, emitter, checker] = args.map(arg => resolve(arg));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-private-optional-record-'));
console.log(out);
const lake = join(bundle, 'backends/lean/.lake');
const packages = readdirSync(join(lake, 'packages')).sort()
  .map(name => join(lake, 'packages', name, '.lake/build/lib/lean')).filter(existsSync);
const env = { ...process.env,
  LEAN_PATH: [out, stage, join(lake, 'build/lib/lean'), ...packages, process.env.LEAN_PATH].filter(Boolean).join(':') };
const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
const sha = file => createHash('sha256').update(readFileSync(file)).digest('hex');
const read = file => readFileSync(join(out, file), 'utf8');
const write = (file, contents) => writeFileSync(join(out, file), contents);
const report = { complete: false, commands: [] };
const save = () => write('report.json', JSON.stringify(report, null, 2) + '\n');
function invoke(label, program, argv) {
  const result = spawnSync(program, argv, { cwd: out, env, encoding: 'utf8', timeout: 120_000,
    maxBuffer: 16 * 1024 * 1024 });
  for (const stream of ['stdout', 'stderr']) write(label + '.' + stream, result[stream] ?? '');
  report.commands.push({ label, program, argv, status: result.status, signal: result.signal, error: result.error?.message });
  save();
  return result;
}
function run(...args) {
  const result = invoke(...args);
  requireProcessSuccess(result, args[0]);
  return result.stdout;
}
const checkLean = (label, file, extra = []) => invoke(label, lean, [...kernel, ...extra, join(out, file)]);

report.revision = run('revision', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();
const source = join(root, 'tools/fixtures/aeneas-private-optional-record.rs');
const llbc = join(out, 'OptionalRecord.llbc');
const charon = join(bundle, 'charon');
const aeneas = join(bundle, 'aeneas');
run('charon', charon, ['rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
  '--dest-file=' + llbc, '--', '--crate-name=optional_record', '--crate-type=lib', '--edition=2024', '-C', 'overflow-checks=on', source]);
run('aeneas', aeneas, ['-backend', 'lean', llbc, '-dest', out, '-namespace', 'OptionalRecordSource']);
requireProcessSuccess(checkLean('source', 'OptionalRecord.lean', ['-o', join(out, 'OptionalRecord.olean')]), 'checked extracted source');
report.inputs = Object.fromEntries(Object.entries({
  source, llbc, charon, aeneas, lean, emitter, checker, extracted: join(out, 'OptionalRecord.lean'),
  exporter: join(stage, 'ExportAeneasScalar.olean'), scalar: join(stage, 'AeneasScalar.olean'),
}).map(([key, file]) => [key, sha(file)]));
const names = roots => roots.map(name => 'OptionalRecordSource.' + name);
const privateFlag = '--private-optional-record';
const modes = ['--private-product-results', privateFlag];
function exportRoots(stem, roots, flags, refusal) {
  const driver = stem + '-driver.lean';
  const options = ['OptionalRecord', names(roots).join(','), stem + '.json', stem + '.lean', stem + '.json',
    '--closed-calls', ...flags];
  write(driver, [
    'import OptionalRecord',
    'import ExportAeneasScalar',
    'open Lean Elab Command',
    'run_cmd do',
    '  let env ← getEnv',
    '  let code ← liftIO (AeneasExport.fromEnvironment env [' + options.map(x => JSON.stringify(x)).join(', ') + '])',
    '  unless code == 0 do throwError "unexpected exporter code {code}"',
    '  logInfo "Optional record export completed"',
    '',
  ].join('\n'));
  const result = checkLean(stem + '-export', driver);
  if (refusal === undefined) requireLeanSuccess(result, stem, 'Optional record export completed');
  else {
    const diagnostic = requireLeanRejection(result, stem);
    assert.equal(result.stderr, '');
    assert.equal(diagnostic.trimEnd(), join(out, driver) + ':4:0: error: ' + refusal);
    assert(!existsSync(join(out, stem + '.lean')) && !existsSync(join(out, stem + '.json')));
  }
}
exportRoots('disabled', ['choose'], ['--private-product-results'],
  'unsupported functional type: Option OptionalRecordSource.Item');
exportRoots('missing-private-envelope', ['choose'], [privateFlag],
  'private optional record requires --private-product-results');
exportRoots('option-parameter', ['optional_param'], modes, 'functional optional record parameters require a separate decoder');
exportRoots('scalar-option', ['scalar'], modes, 'private optional record requires a nominal record payload');
exportRoots('product-option', ['nonnominal'], modes, 'private optional record requires a flat scalar nominal record');

const stem = 'OptionalEvidence';
const roots = ['choose', 'sentinel', 'selected', 'other'];
exportRoots(stem, roots, modes);
const certificate = read(stem + '.lean');
const bytes = read(stem + '.json');
const envelope = JSON.parse(bytes);
assert.deepEqual(Object.keys(envelope), ['private_aeneas_result']);
const unit = envelope.private_aeneas_result;
const fields = [{ name: 'key', ty: 'u32' }, { name: 'active', ty: 'bool' }];
const shape = ['u32', 'bool'];
assert.deepEqual(unit.records, names(['Item', 'Other']).map(name => ({ name, fields })));
assert.deepEqual(unit.functions.map(fn => fn.name), names(roots));
const [choose, sentinel, selected, other] = unit.functions;
const none = ['ret', ['optional_record_none', 0]];
assert.deepEqual(choose.body, ['branch', ['param', 0],
  ['ret', ['optional_record_some', 0, shape, ['record', 0, [['param', 1], ['param', 2]]]]], none]);
assert.deepEqual(sentinel.body, ['branch', ['equal', ['param', 0], ['literal', 0]], none,
  ['ret', ['optional_record_some', 0, shape, ['record', 0, [['param', 0], ['boolean', true]]]]]]);
assert.deepEqual(selected.body, ['bind', { optional_record: 0 },
  ['call', choose.name, [['param', 0], ['param', 1], ['param', 2]]],
  ['match_optional_record', 0, shape, ['local', 0], ['ret', ['field', 0, 0, ['local', 1]]], ['ret', ['param', 3]]]]);
assert.deepEqual(other.body, ['ret', ['optional_record_some', 1, shape, ['param', 0]]]);
requireClosedCompletion(checkLean('whole', stem + '.lean', ['-o', join(out, stem + '.olean')]),
  certificate, stem, roots.length);

write('OptionalValues.lean', readFileSync(join(root, 'tools/fixtures/AeneasPrivateOptionalRecordValues.lean'), 'utf8'));
const values = checkLean('values', 'OptionalValues.lean');
requireLeanSuccess(values, 'optional record values', "'constructor_refuses_a_nonrecord' ");
for (const claim of ['some_zero_is_present', 'ordinary_none_is_absent', 'maximum_is_preserved',
  'sentinel_zero_is_absent', 'present_selects_the_payload', 'absent_uses_saved_fallback',
  'wrong_option_nominal_refused', 'wrong_record_nominal_refused', 'wrong_field_type_refused',
  'missing_field_refused', 'constructor_refuses_a_nonrecord']) assert(values.stdout.includes("'" + claim + "' "));

const changed = structuredClone(envelope);
const payload = changed.private_aeneas_result.functions[0].body[2][1][3];
payload[2][0] = ['literal', 0];
const forged = mutateProgramCertificate(certificate, 0,
  '(.record 0 [(.param 1),(.param 2)])', '(.record 0 [(.literal ⟨0, by decide⟩),(.param 2)])',
  JSON.stringify(choose.body[2][1][3]), JSON.stringify(payload));
try {
  write(stem + '.json', JSON.stringify(changed));
  const stale = requireKernelFalseClaim(checkLean('stale-option-bytes', stem + '.lean'), 'stale optional record bytes');
  assert.match(stale, /json_matches' depends on axioms: \[[^\]]*\bsorryAx\b/);
  const calleeOnly = withoutSourceProofs(forged);
  write(stem + '.lean', calleeOnly);
  requireClosedCompletion(checkLean('coherent-payload-bytes', stem + '.lean'), calleeOnly,
    'coherent wrong optional payload', roots.length, 'callee-only');
  write(stem + '.lean', forged);
  const wrong = requireKernelFalseClaim(checkLean('wrong-payload-source', stem + '.lean'), 'wrong optional payload');
  assert.match(wrong, /source_eq0' depends on axioms: \[[^\]]*\bsorryAx\b/);
  assert.match(wrong, /json_matches' depends on axioms: \[propext, Classical.choice, Quot.sound\]/);
} finally {
  write(stem + '.json', bytes);
  write(stem + '.lean', certificate);
}
write('unwrapped.json', JSON.stringify(unit));
write('manifest.json', JSON.stringify({ roots: [selected.name],
  exports: [{ name: 'selected', function: 2 }], boundary: 'checked_rust_scalars' }));
for (const [label, tool, outputs] of [['emit', emitter, ['unexpected.mjs']], ['check', checker, []]]) {
  for (const [input, diagnostic] of [[stem, 'unknown field `private_aeneas_result`'],
    ['unwrapped', 'data did not match any variant of untagged enum Scalar']]) {
    const result = invoke(input + '-public-' + label, tool, ['aeneas', input + '.json', 'manifest.json', ...outputs]);
    requireLeanRejection(result, 'public option record ' + label, diagnostic);
    assert.equal(result.stdout, '');
  }
  assert(!existsSync(join(out, 'unexpected.mjs')) && !existsSync(join(out, 'unexpected.d.mts')));
}
report.artifacts = { document: sha(join(out, stem + '.json')), certificate: sha(join(out, stem + '.lean')) };
report.complete = true;
save();
console.log('Private Rust optional record source, callee, exact bytes, malformed payload and public refusal checks passed.');
