// Checked Rust enum/Unit result values inside the private Aeneas artifact.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { mutateProgramCertificate, withoutSourceProofs } from './aeneas_certificate.mjs';
import { requireEnumCompletion, requireEnumResultConversion } from './aeneas_enum_checks.mjs';
import { requireKernelFalseClaim, requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 5, 'usage: aeneas_private_action_result.mjs STAGE BUNDLE LEAN EMITTER CHECKER');
const [stage, bundle, lean, emitter, checker] = args.map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-private-action-result-'));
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

report.revision = run('revision', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();
const source = join(root, 'tools/fixtures/aeneas-private-action-result.rs');
const llbc = join(out, 'ActionResult.llbc');
const generated = join(out, 'ActionResult.lean');
const charon = join(bundle, 'charon');
const aeneas = join(bundle, 'aeneas');
run('charon', charon, ['rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
  '--dest-file=' + llbc, '--', '--crate-name=action_result', '--crate-type=lib', '--edition=2024', '-C', 'overflow-checks=on', source]);
run('aeneas', aeneas, ['-backend', 'lean', llbc, '-dest', out, '-namespace', 'ActionResultSource']);
run('source', lean, [...kernel, '-o', join(out, 'ActionResult.olean'), generated]);
report.inputs = Object.fromEntries(Object.entries({
  source, llbc, generated, lean, charon, aeneas, emitter, checker,
  exporter: join(stage, 'ExportAeneasScalar.olean'), scalar: join(stage, 'AeneasScalar.olean'),
}).map(([name, file]) => [name, sha(file)]));
const resultMode = '--private-enum-result';
const enumMatchMode = '--private-enum-match';
const privateModes = ['--private-product-results', '--private-enum-parameters', resultMode];
function exportFixture(label, roots, modes, refusal) {
  const driver = join(out, label + '-driver.lean');
  const names = roots.map(name => 'ActionResultSource.' + name);
  const options = ['ActionResult', names.join(','), label + '.json', label + '.lean', label + '.json',
    '--closed-calls', ...modes];
  writeFileSync(driver, [
    'import ActionResult',
    'import ExportAeneasScalar',
    'open Lean Elab Command',
    'run_cmd do',
    '  let env ← getEnv',
    '  let code ← liftIO (AeneasExport.fromEnvironment env [' + options.map(s => JSON.stringify(s)).join(', ') + '])',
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
const unsupported = 'unsupported functional type: Aeneas.Std.core.result.Result ActionResultSource.Mode Unit';
exportFixture('public-result', ['convert'], [], unsupported);
exportFixture('private-without-opt-in', ['convert'], ['--private-product-results'], unsupported);
exportFixture('without-private-envelope', ['convert'], [resultMode], 'private enum result requires --private-product-results');
exportFixture('result-parameter', ['unsupported_parameter'], privateModes, 'functional enum result parameters require a separate decoder');
exportFixture('nonunit-error', ['unsupported_error'], privateModes, 'private enum result requires a Unit error');
exportFixture('nonenum-success', ['unsupported_success'], privateModes, 'private enum result requires a checked fieldless enum success type');
exportFixture('matcher-without-opt-in', ['accepts'], ['--private-product-results'], unsupported);

exportFixture('fieldless-without-opt-in', ['dispatch'], privateModes,
  'functional fieldless enum matcher requires separate lowering');
exportFixture('fieldless-without-private-envelope', ['fieldless'], [enumMatchMode],
  'private enum match requires --private-product-results');

const stem = 'ActionEvidence';
const roots = ['convert', 'forward', 'wrap', 'accepts', 'select', 'dispatch'];
exportFixture(stem, roots, [...privateModes, enumMatchMode]);
const bytes = read(stem + '.json');
const certificate = read(stem + '.lean');
const parsed = JSON.parse(bytes);
assert.deepEqual(Object.keys(parsed), ['private_aeneas_result']);
const unit = parsed.private_aeneas_result;
const tags = [7, 2147483649, 4294967295];
assert.deepEqual(unit.enums, [{ name: 'ActionResultSource.Mode', discriminants: tags }]);
assert.deepEqual(unit.functions.map(fn => fn.name), [...roots, 'checked_convert', 'open_mode', 'reset_mode'].map(name => 'ActionResultSource.' + name));
requireEnumResultConversion(unit.functions[0], tags);
assert.deepEqual(unit.functions[1].body, ['call', 'ActionResultSource.convert', [['param', 0]]]);
assert.deepEqual(unit.functions[2].body, ['ret', ['enum_result_ok', 0, ['param', 0]]]);
assert.deepEqual(unit.functions[3].body, ['bind', { enum_result: 0 },
  ['call', 'ActionResultSource.convert', [['param', 0]]],
  ['match_enum_result', 0, tags, ['local', 0], ['ret', ['boolean', true]], ['ret', ['boolean', false]]]]);
assert.deepEqual(unit.functions[4].body, ['bind', { enum_result: 0 },
  ['call', 'ActionResultSource.checked_convert', [['param', 0], ['param', 1]]],
  ['match_enum_result', 0, tags, ['local', 0], ['ret', ['local', 1]], ['ret', ['param', 2]]]]);
assert.deepEqual(unit.functions[5].body, ['bind', { enum_result: 0 },
  ['call', 'ActionResultSource.checked_convert', [['param', 0], ['param', 1]]],
  ['match_enum_result', 0, tags, ['local', 0], ['match_enum', 0, ['local', 1], [
    [tags[0], ['call', 'ActionResultSource.open_mode', [['param', 2]]]],
    [tags[1], ['ret', ['param', 2]]],
    [tags[2], ['call', 'ActionResultSource.reset_mode', [['param', 2]]]],
  ]], ['ret', ['param', 2]]]]);
assert.deepEqual(unit.functions[6].body, ['bind', 'u32', ['add', ['param', 0], ['param', 1]],
  ['call', 'ActionResultSource.convert', [['local', 0]]]]);
const proofArgs = [...kernel, join(out, stem + '.lean')];
requireEnumCompletion(invoke('whole', lean, [...kernel, '-o', join(out, stem + '.olean'), proofArgs.at(-1)]),
  certificate, unit, stem);
assert.match(read('whole.stdout'), /^'AeneasCallsArtifact.enum_match0' depends on axioms: \[propext, Classical.choice, Quot.sound\]$/m);
write('ActionValues.lean', readFileSync(join(root, 'tools/fixtures/AeneasPrivateActionResultValues.lean')));
const values = invoke('values-and-malformed-witnesses', lean, [...kernel, join(out, 'ActionValues.lean')]);
requireLeanSuccess(values, 'Action result controls', "'checked_overflow_skips_both_arms' ");
for (const claim of ['seven_is_open', 'wide_tag_is_close', 'max_tag_is_reset', 'invalid_code_returns_err',
  'outer_failure_propagates', 'unknown_wrapped_tag_refused', 'wrong_wrapped_enum_refused',
  'wrong_success_witness_refused', 'wrong_success_layout_refused', 'source_match_takes_ok_branch', 'source_match_takes_err_branch',
  'matched_payload_keeps_wide_tag', 'matched_payload_keeps_max_tag', 'known_err_uses_fallback',
  'matcher_unknown_tag_refused', 'matcher_wrong_nominal_refused', 'matcher_wrong_value_refused',
  'checked_overflow_skips_both_arms', 'opens_without_running_reset', 'closes_without_running_calls',
  'reset_preserves_selected_failure', 'bad_code_skips_enum_dispatch', 'dispatch_precheck_failure',
  'enum_dispatch_refuses_wrong_layout', 'enum_dispatch_refuses_unknown_tag'])
  assert.match(values.stdout, new RegExp("^'" + claim +
    "' (depends on axioms: \\[propext, Classical.choice, Quot.sound\\]|does not depend on any axioms)$", 'm'));

const changed = structuredClone(unit);
changed.functions[0].body[2][1][2][2] = 8;
const forged = mutateProgramCertificate(certificate, 0, '(.enumLiteral 0 ⟨7, by decide⟩)',
  '(.enumLiteral 0 ⟨8, by decide⟩)', '["enum_literal",0,7]', '["enum_literal",0,8]');
try {
  write(stem + '.json', JSON.stringify({ private_aeneas_result: changed }));
  const stale = requireKernelFalseClaim(invoke('stale-tag-bytes', lean, proofArgs), 'stale result tag bytes');
  assert.match(stale, /json_matches' depends on axioms: \[[^\]]*\bsorryAx\b/);
  const calleeOnly = withoutSourceProofs(forged);
  write(stem + '.lean', calleeOnly);
  requireEnumCompletion(invoke('coherent-tag-bytes', lean, proofArgs), calleeOnly, changed, 'coherent wrong tag', 'callee-only');
  write(stem + '.lean', forged);
  const wrong = requireKernelFalseClaim(invoke('wrong-tag-source', lean, proofArgs), 'wrong returned enum tag');
  assert.match(wrong, /source_eq0' depends on axioms: \[[^\]]*\bsorryAx\b/);
  assert.match(wrong, /json_matches' depends on axioms: \[propext, Classical.choice, Quot.sound\]/);
} finally {
  write(stem + '.json', bytes);
  write(stem + '.lean', certificate);
}
const wrongMatch = structuredClone(unit);
wrongMatch.functions[4].body[3][4] = ['ret', ['param', 2]];
const forgedMatch = mutateProgramCertificate(certificate, 4, '(.ret (.local 1))', '(.ret (.param 2))',
  '["ret",["local",1]]', '["ret",["param",2]]');
try {
  write(stem + '.json', JSON.stringify({ private_aeneas_result: wrongMatch }));
  const stale = requireKernelFalseClaim(invoke('stale-matcher-bytes', lean, proofArgs), 'stale Result matcher bytes');
  assert.match(stale, /json_matches' depends on axioms: \[[^\]]*\bsorryAx\b/);
  const calleeOnly = withoutSourceProofs(forgedMatch);
  write(stem + '.lean', calleeOnly);
  requireEnumCompletion(invoke('coherent-payload-bytes', lean, proofArgs), calleeOnly, wrongMatch,
    'coherent wrong Result payload', 'callee-only');
  write(stem + '.lean', forgedMatch);
  const wrong = requireKernelFalseClaim(invoke('wrong-payload-source', lean, proofArgs), 'wrong matched Result payload');
  assert.match(wrong, /source_eq4' depends on axioms: \[[^\]]*\bsorryAx\b/);
  assert.match(wrong, /json_matches' depends on axioms: \[propext, Classical.choice, Quot.sound\]/);
} finally {
  write(stem + '.json', bytes);
  write(stem + '.lean', certificate);
}
const wrongDispatch = structuredClone(unit);
wrongDispatch.functions[5].body[3][4][3][0][1][1] = 'ActionResultSource.reset_mode';
const forgedDispatch = mutateProgramCertificate(certificate, 5,
  '(.call "ActionResultSource.open_mode" [(.param 2)])', '(.call "ActionResultSource.reset_mode" [(.param 2)])',
  '["call","ActionResultSource.open_mode",[["param",2]]]', '["call","ActionResultSource.reset_mode",[["param",2]]]');
try {
  write(stem + '.json', JSON.stringify({ private_aeneas_result: wrongDispatch }));
  const stale = requireKernelFalseClaim(invoke('stale-dispatch-bytes', lean, proofArgs), 'stale enum dispatch bytes');
  assert.match(stale, /json_matches' depends on axioms: \[[^\]]*\bsorryAx\b/);
  const calleeOnly = withoutSourceProofs(forgedDispatch);
  write(stem + '.lean', calleeOnly);
  requireEnumCompletion(invoke('coherent-dispatch-bytes', lean, proofArgs), calleeOnly, wrongDispatch,
    'coherent wrong dispatch branch', 'callee-only');
  write(stem + '.lean', forgedDispatch);
  const wrong = requireKernelFalseClaim(invoke('wrong-dispatch-source', lean, proofArgs), 'wrong enum dispatch branch');
  assert.match(wrong, /source_eq5' depends on axioms: \[[^\]]*\bsorryAx\b/);
  assert.match(wrong, /json_matches' depends on axioms: \[propext, Classical.choice, Quot.sound\]/);
} finally {
  write(stem + '.json', bytes);
  write(stem + '.lean', certificate);
}
write('manifest.json', JSON.stringify({ roots: [unit.functions[0].name], exports: [{ name: 'convert', function: 0 }],
  boundary: 'checked_rust_scalars' }));
write('unwrapped.json', JSON.stringify(unit));
for (const [input, diagnostic] of [
  [stem, 'unknown field \x60private_aeneas_result\x60'],
  ['unwrapped', 'data did not match any variant of untagged enum Scalar'],
]) {
  const output = input + '-escaped.mjs';
  for (const [label, tool, outputs] of [['emit', emitter, [output]], ['check', checker, []]]) {
    const result = invoke(input + '-public-' + label, tool, ['aeneas', input + '.json', 'manifest.json', ...outputs]);
    requireLeanRejection(result, 'public ' + label, diagnostic);
    assert.equal(result.stdout, '');
  }
  assert(!existsSync(join(out, output)) && !existsSync(join(out, input + '-escaped.d.mts')));
}
const fieldless = 'FieldlessEvidence';
exportFixture(fieldless, ['fieldless'], ['--private-product-results', '--private-enum-parameters', enumMatchMode]);
const direct = JSON.parse(read(fieldless + '.json')).private_aeneas_result;
assert.equal(direct.functions.length, 1);
assert.deepEqual(direct.functions[0].body, ['match_enum', 0, ['param', 0],
  tags.map((tag, index) => [tag, ['ret', ['literal', index + 1]]])]);
const directProof = read(fieldless + '.lean');
requireEnumCompletion(invoke('direct-whole', lean, [...kernel, join(out, fieldless + '.lean')]), directProof, direct, fieldless);
write('fieldless-unwrapped.json', JSON.stringify(direct));
write('fieldless-manifest.json', JSON.stringify({ roots: [direct.functions[0].name],
  exports: [{ name: 'fieldless', function: 0 }], boundary: 'checked_rust_scalars' }));
for (const [label, tool, outputs] of [['emit', emitter, ['fieldless-public.mjs']], ['check', checker, []]]) {
  const result = invoke('fieldless-unwrapped-public-' + label, tool,
    ['aeneas', 'fieldless-unwrapped.json', 'fieldless-manifest.json', ...outputs]);
  requireLeanRejection(result, 'public direct match ' + label, 'unsupported Aeneas result/effect node');
  assert.equal(result.stdout, '');
}
assert(!existsSync(join(out, 'fieldless-public.mjs')) && !existsSync(join(out, 'fieldless-public.d.mts')));
report.directDispatch = { document: sha(join(out, fieldless + '.json')), certificate: sha(join(out, fieldless + '.lean')) };
report.artifacts = { document: sha(join(out, stem + '.json')), certificate: sha(join(out, stem + '.lean')) };
report.complete = true;
save();
console.log('Private Rust enum result conversion and matching, exact bytes, malformed witnesses and public refusals passed.');
