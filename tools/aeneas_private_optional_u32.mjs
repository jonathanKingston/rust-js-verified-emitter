// Checked private option lowering from fresh Rust extraction.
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
assert.equal(args.length, 5, 'usage: aeneas_private_optional_u32.mjs STAGE BUNDLE LEAN EMITTER CHECKER');
const [stage, bundle, lean, emitter, checker] = args.map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-private-option-check-'));
console.log(out);
const lake = join(bundle, 'backends/lean/.lake');
const packages = readdirSync(join(lake, 'packages')).sort()
  .map(name => join(lake, 'packages', name, '.lake/build/lib/lean')).filter(existsSync);
const env = {
  ...process.env,
  LEAN_PATH: [out, stage, join(lake, 'build/lib/lean'), ...packages, process.env.LEAN_PATH].filter(Boolean).join(':'),
};
const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
const report = { complete: false, commands: [] };
const read = file => readFileSync(join(out, file), 'utf8');
const write = (file, data) => writeFileSync(join(out, file), data);
const sha = file => createHash('sha256').update(readFileSync(file)).digest('hex');
const save = () => write('report.json', JSON.stringify(report, null, 2) + '\n');
function invoke(label, command, argv) {
  const result = spawnSync(command, argv, { cwd: out, env, encoding: 'utf8', timeout: 120_000, maxBuffer: 16 * 1024 * 1024 });
  for (const stream of ['stdout', 'stderr']) write(label + '.' + stream, result[stream] ?? '');
  report.commands.push({ label, command, argv, status: result.status, signal: result.signal, error: result.error?.message });
  save();
  return result;
}
function run(...args) {
  const result = invoke(...args);
  requireProcessSuccess(result, args[0]);
  return result.stdout;
}
const proofOnly = '--private-product-results';
const optionMode = '--private-optional-u32';
const names = ['absent', 'zero', 'maximum', 'preserve', 'set_editing', 'from_callee'].map(name => 'OptionalEditingSource.' + name);
function exportFixture(label, roots, modes, refusal) {
  const driver = join(out, label + '-driver.lean');
  const exportArgs = ['OptionalEditing', roots.join(','), label + '.json', label + '.lean', label + '.json',
    '--closed-calls', ...modes];
  writeFileSync(driver, [
    'import OptionalEditing',
    'import ExportAeneasScalar',
    'open Lean Elab Command',
    'run_cmd do',
    '  let env ← getEnv',
    '  let code ← liftIO (AeneasExport.fromEnvironment env [' + exportArgs.map(s => JSON.stringify(s)).join(', ') + '])',
    '  unless code == 0 do throwError "unexpected exporter code {code}"',
    '  logInfo "Aeneas export completed"',
    '',
  ].join('\n'));
  const result = invoke(label + '-export', lean, [...kernel, driver]);
  if (refusal) {
    const diagnostic = requireLeanRejection(result, label);
    assert.equal(result.stderr, '');
    assert.equal(diagnostic.trimEnd(), driver + ':4:0: error: ' + refusal);
    assert(!existsSync(join(out, label + '.json')) && !existsSync(join(out, label + '.lean')));
  } else {
    requireLeanSuccess(result, label, 'Aeneas export completed');
  }
}

report.revision = run('revision', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();
const source = join(root, 'tools/fixtures/aeneas-private-optional-u32.rs');
const llbc = join(out, 'OptionalEditing.llbc');
const generated = join(out, 'OptionalEditing.lean');
run('charon', join(bundle, 'charon'), ['rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
  '--dest-file=' + llbc, '--', '--crate-name=optional_editing', '--crate-type=lib', '--edition=2024', '-C', 'overflow-checks=on', source]);
run('aeneas', join(bundle, 'aeneas'), ['-backend', 'lean', llbc, '-dest', out, '-namespace', 'OptionalEditingSource']);
run('source', lean, [...kernel, '-o', join(out, 'OptionalEditing.olean'), generated]);
report.inputs = Object.fromEntries(Object.entries({
  source, llbc, generated, lean, emitter, checker, charon: join(bundle, 'charon'), aeneas: join(bundle, 'aeneas'),
  exporter: join(stage, 'ExportAeneasScalar.olean'), model: join(stage, 'AeneasScalar.olean'),
}).map(([name, file]) => [name, sha(file)]));

const first = 'unsupported functional type: Option Aeneas.Std.U32';
exportFixture('public-return', [names[1]], [], first);
exportFixture('public-argument', [names[3]], [], first);
exportFixture('without-opt-in', [names[4]], [proofOnly], first);
exportFixture('without-private-envelope', [names[1]], [optionMode], 'private optional u32 requires --private-product-results');
exportFixture('wrong-width', ['OptionalEditingSource.unsupported_byte'], [proofOnly, optionMode],
  'unsupported functional type: Option Aeneas.Std.U8');
exportFixture('unsupported-match', ['OptionalEditingSource.unsupported_match'], [proofOnly, optionMode], 'expected u8/u32 matcher');
const stem = 'OptionEvidence';
exportFixture(stem, names, [proofOnly, optionMode]);
const certificate = read(stem + '.lean');
const bytes = read(stem + '.json');
const parsed = JSON.parse(bytes);
assert.deepEqual(Object.keys(parsed), ['private_aeneas_result']);
const unit = parsed.private_aeneas_result;
const functions = unit.functions;
assert.deepEqual(functions.map(fn => fn.name), [...names, 'OptionalEditingSource.wrap']);
assert.deepEqual(functions.slice(0, 3).map(fn => fn.body), [
  ['ret', ['optional_u32_none']],
  ['ret', ['optional_u32_some', ['literal', 0]]],
  ['ret', ['optional_u32_some', ['literal', 4294967295]]],
]);
assert.deepEqual(functions[3].parameters, ['optional_u32']);
assert.deepEqual(unit.records[0].fields, [{ name: 'editing', ty: 'optional_u32' }, { name: 'dirty', ty: 'bool' }]);
const proofArgs = [...kernel, join(out, stem + '.lean')];
requireClosedCompletion(
  invoke('fixture-whole', lean, [...kernel, '-o', join(out, stem + '.olean'), proofArgs.at(-1)]),
  certificate, stem, functions.length);
write('OptionValues.lean', readFileSync(join(root, 'tools/fixtures/AeneasPrivateOptionalU32Values.lean')));
const controls = invoke('values-and-malformed-witnesses', lean, [...kernel, join(out, 'OptionValues.lean')]);
requireLeanSuccess(controls, 'Option controls', "'wrong_payload_width_refused' ");
for (const claim of ['none_from_source', 'present_zero_from_source', 'maximum_from_source', 'call_preserves_option',
  'wrong_option_argument_refused', 'wrong_option_field_refused', 'wrong_payload_width_refused'])
  assert.match(controls.stdout, new RegExp("^'" + claim + "' ", 'm'));

const changed = structuredClone(parsed);
changed.private_aeneas_result.functions[1].body[1][1][1] = 1;
const forged = mutateProgramCertificate(certificate, 1, '(.literal ⟨0, by decide⟩)', '(.literal ⟨1, by decide⟩)',
  '["literal",0]', '["literal",1]');
try {
  write(stem + '.json', JSON.stringify(changed));
  const stale = requireKernelFalseClaim(invoke('stale-option-bytes', lean, proofArgs), 'stale option bytes');
  assert.match(stale, /json_matches' depends on axioms: \[[^\]]*\bsorryAx\b/);
  const calleeOnly = withoutSourceProofs(forged);
  write(stem + '.lean', calleeOnly);
  requireClosedCompletion(invoke('coherent-forgery-bytes', lean, proofArgs), calleeOnly, stem, functions.length, 'callee-only');
  write(stem + '.lean', forged);
  const mismatch = requireKernelFalseClaim(invoke('wrong-option-source', lean, proofArgs), 'wrong option payload');
  assert.match(mismatch, /source_eq1' depends on axioms: \[[^\]]*\bsorryAx\b/);
  assert.match(mismatch, /json_matches' depends on axioms: \[propext, Classical.choice, Quot.sound\]/);
} finally {
  write(stem + '.json', bytes);
  write(stem + '.lean', certificate);
}
write('public-manifest.json', JSON.stringify({
  roots: [names[1]], exports: [{ name: 'zero', function: 1 }], boundary: 'checked_rust_scalars',
}));
write('unwrapped.json', JSON.stringify(unit));
for (const [input, diagnostic] of [
  [stem, 'unknown field \x60private_aeneas_result\x60'],
  ['unwrapped', 'data did not match any variant of untagged enum Scalar'],
]) {
  const module = input + '-escaped.mjs';
  for (const [kind, tool, outputs] of [['emit', emitter, [module]], ['check', checker, []]]) {
    const result = invoke(input + '-public-' + kind, tool, ['aeneas', input + '.json', 'public-manifest.json', ...outputs]);
    requireLeanRejection(result, 'public ' + kind, diagnostic);
    assert.equal(result.stdout, '');
  }
  assert(!existsSync(join(out, module)) && !existsSync(join(out, input + '-escaped.d.mts')));
}
report.artifacts = { document: sha(join(out, stem + '.json')), certificate: sha(join(out, stem + '.lean')) };
report.complete = true;
save();
console.log('Private Option<u32> source, callee, byte, malformed witness, and public refusal checks passed.');
