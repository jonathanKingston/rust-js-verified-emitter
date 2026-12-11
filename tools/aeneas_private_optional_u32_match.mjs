// Reproduce the checked private Option<u32> fragment from genuine Rust.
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
assert.equal(args.length, 5, 'usage: aeneas_private_optional_u32_match.mjs STAGE BUNDLE LEAN EMITTER CHECKER');
const [stage, bundle, lean, emitter, checker] = args.map(arg => resolve(arg));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-private-optional-u32-match-'));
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
const source = join(root, 'tools/fixtures/aeneas-private-optional-u32-match.rs');
const llbc = join(out, 'OptionalU32Match.llbc');
const charon = join(bundle, 'charon');
const aeneas = join(bundle, 'aeneas');
run('charon', charon, ['rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
  '--dest-file=' + llbc, '--', '--crate-name=optional_u32_match', '--crate-type=lib', '--edition=2024', '-C', 'overflow-checks=on', source]);
run('aeneas', aeneas, ['-backend', 'lean', llbc, '-dest', out, '-namespace', 'OptionalU32MatchSource']);
requireProcessSuccess(checkLean('source', 'OptionalU32Match.lean', ['-o', join(out, 'OptionalU32Match.olean')]), 'checked extracted source');
report.inputs = Object.fromEntries(Object.entries({
  source, llbc, charon, aeneas, lean, emitter, checker, extracted: join(out, 'OptionalU32Match.lean'),
  exporter: join(stage, 'ExportAeneasScalar.olean'), scalar: join(stage, 'AeneasScalar.olean'),
}).map(([key, file]) => [key, sha(file)]));
const names = roots => roots.map(name => 'OptionalU32MatchSource.' + name);
const privateFlag = '--private-optional-u32-match';
const optionMode = '--private-optional-u32';
const modes = ['--private-product-results', optionMode, privateFlag];
function exportRoots(stem, roots, flags, refusal) {
  const driver = stem + '-driver.lean';
  const options = ['OptionalU32Match', names(roots).join(','), stem + '.json', stem + '.lean', stem + '.json',
    '--closed-calls', ...flags];
  write(driver, [
    'import OptionalU32Match',
    'import ExportAeneasScalar',
    'open Lean Elab Command',
    'run_cmd do',
    '  let env ← getEnv',
    '  let code ← liftIO (AeneasExport.fromEnvironment env [' + options.map(x => JSON.stringify(x)).join(', ') + '])',
    '  unless code == 0 do throwError "unexpected exporter code {code}"',
    '  logInfo "Optional u32 match export completed"',
    '',
  ].join('\n'));
  const result = checkLean(stem + '-export', driver);
  if (refusal === undefined) requireLeanSuccess(result, stem, 'Optional u32 match export completed');
  else {
    const diagnostic = requireLeanRejection(result, stem);
    assert.equal(result.stderr, '');
    assert.equal(diagnostic.trimEnd(), join(out, driver) + ':4:0: error: ' + refusal);
    assert(!existsSync(join(out, stem + '.lean')) && !existsSync(join(out, stem + '.json')));
  }
}
exportRoots('disabled', ['select'], modes.slice(0, -1), 'expected u8/u32 matcher');
const privateRefusal = 'private optional u32 matching requires --private-optional-u32 and --private-product-results';
exportRoots('missing-private-envelope', ['select'], [optionMode, privateFlag], privateRefusal);
exportRoots('missing-option-constructors', ['select'], ['--private-product-results', privateFlag], privateRefusal);
exportRoots('unsupported-option-width', ['other'], modes, 'unsupported functional type: Option Aeneas.Std.U8');

const stem = 'MatchEvidence';
const roots = ['select', 'checked_select', 'direct'];
exportRoots(stem, roots, modes);
const certificate = read(stem + '.lean');
const bytes = read(stem + '.json');
const envelope = JSON.parse(bytes);
assert.deepEqual(Object.keys(envelope), ['private_aeneas_result']);
const unit = envelope.private_aeneas_result;
assert.deepEqual(unit.functions.map(fn => fn.name), names([...roots, 'choose', 'checked_choice']));
const [select, checked, direct, choose, checkedChoice] = unit.functions;
assert.deepEqual(select.body, ['bind', 'optional_u32', ['call', choose.name, [['param', 0], ['param', 1]]],
  ['match_optional_u32', ['local', 0], ['ret', ['local', 1]], ['ret', ['param', 2]]]]);
assert.deepEqual(checked.body, ['bind', 'optional_u32', ['call', checkedChoice.name, [['param', 0], ['param', 1]]],
  ['match_optional_u32', ['local', 0], ['sub', ['local', 1], ['param', 2]], ['ret', ['param', 3]]]]);
assert.deepEqual(direct.body, ['match_optional_u32', ['param', 0], ['ret', ['local', 0]], ['ret', ['param', 1]]]);
requireClosedCompletion(checkLean('whole', stem + '.lean', ['-o', join(out, stem + '.olean')]),
  certificate, stem, unit.functions.length);

write('MatchValues.lean', readFileSync(join(root, 'tools/fixtures/AeneasPrivateOptionalU32MatchValues.lean'), 'utf8'));
const values = checkLean('values', 'MatchValues.lean');
requireLeanSuccess(values, 'optional u32 match values', "'failure_inside_the_some_arm_propagates' ");
for (const claim of ['zero_is_a_present_payload', 'maximum_is_a_present_payload', 'none_uses_the_saved_fallback',
  'unwrapped_u32_is_not_an_option', 'missing_subject_refuses', 'other_option_layout_refuses',
  'absent_choice_skips_both_arithmetic_operations', 'overflow_before_the_match_propagates',
  'failure_inside_the_some_arm_propagates']) assert(values.stdout.includes("'" + claim + "' "));

const changed = structuredClone(envelope);
changed.private_aeneas_result.functions[0].body[3][2] = ['ret', ['param', 2]];
const forged = mutateProgramCertificate(certificate, 0, '(.ret (.local 1))', '(.ret (.param 2))',
  '["ret",["local",1]]', '["ret",["param",2]]');
try {
  write(stem + '.json', JSON.stringify(changed));
  const stale = requireKernelFalseClaim(checkLean('stale-match-bytes', stem + '.lean'), 'stale optional u32 match bytes');
  assert.match(stale, /json_matches' depends on axioms: \[[^\]]*\bsorryAx\b/);
  const calleeOnly = withoutSourceProofs(forged);
  write(stem + '.lean', calleeOnly);
  requireClosedCompletion(checkLean('coherent-payload-bytes', stem + '.lean'), calleeOnly,
    'coherent wrong Some payload', unit.functions.length, 'callee-only');
  write(stem + '.lean', forged);
  const wrong = requireKernelFalseClaim(checkLean('wrong-payload-source', stem + '.lean'), 'wrong optional u32 payload');
  assert.match(wrong, /source_eq0' depends on axioms: \[[^\]]*\bsorryAx\b/);
  assert.match(wrong, /json_matches' depends on axioms: \[propext, Classical.choice, Quot.sound\]/);
} finally {
  write(stem + '.json', bytes);
  write(stem + '.lean', certificate);
}
write('unwrapped.json', JSON.stringify(unit));
write('manifest.json', JSON.stringify({ roots: [select.name],
  exports: [{ name: 'select', function: 0 }], boundary: 'checked_rust_scalars' }));
for (const [label, tool, outputs] of [['emit', emitter, ['unexpected.mjs']], ['check', checker, []]]) {
  for (const [input, diagnostic] of [[stem, 'unknown field `private_aeneas_result`'],
    ['unwrapped', 'data did not match any variant of untagged enum Scalar']]) {
    const result = invoke(input + '-public-' + label, tool, ['aeneas', input + '.json', 'manifest.json', ...outputs]);
    requireLeanRejection(result, 'public optional u32 match ' + label, diagnostic);
    assert.equal(result.stdout, '');
  }
  assert(!existsSync(join(out, 'unexpected.mjs')) && !existsSync(join(out, 'unexpected.d.mts')));
}
report.artifacts = { document: sha(join(out, stem + '.json')), certificate: sha(join(out, stem + '.lean')) };
report.complete = true;
save();
console.log('Private Rust optional u32 match source, errors, exact bytes, malformed witnesses and public refusal checks passed.');
