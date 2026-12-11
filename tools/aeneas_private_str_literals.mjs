// Check literal extraction, functional equivalence and exact UTF-8 artifact bytes.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { bindBorrowedText } from './aeneas_borrowed_text_externals.mjs';
import { mutateProgramCertificate, withoutSourceProofs } from './aeneas_certificate.mjs';
import { requireClosedCompletion } from './aeneas_completion.mjs';
import { requireKernelFalseClaim, requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 7,
  'usage: aeneas_private_str_literals.mjs STAGE BUNDLE LEAN EMITTER CHECKER CHECKED_BROWSER REPAIRED_AENEAS');
const [stage, bundle, lean, emitter, checker, browser, aeneas] = args.map(arg => resolve(arg));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-private-str-literals-'));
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
const manifest = join(browser, 'input-manifest.json');
const accepted = JSON.parse(readFileSync(join(browser, 'accepted.json'), 'utf8'));
assert(accepted.complete && accepted.checks.every(check => check.status === 0 && check.fresh_object));
assert.equal(sha(manifest), accepted.manifest);
assert.equal(sha(aeneas), JSON.parse(readFileSync(manifest, 'utf8')).binary);
const report = { complete: false, browserGenerationManifest: sha(manifest), commands: [] };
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
function checkLean(label, file, extra = []) {
  return invoke(label, lean, [...kernel, ...extra, join(out, file)]);
}

report.revision = run('revision', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();
const source = join(root, 'tools/fixtures/aeneas-private-str-literals.rs');
const directory = join(out, 'Literal');
const llbc = join(out, 'Literal.llbc');
const charon = join(bundle, 'charon');
mkdirSync(directory);
run('charon', charon, ['rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
  '--dest-file=' + llbc, '--', '--crate-name=str_literal', '--crate-type=lib', '--edition=2024', '-C', 'overflow-checks=on', source]);
run('aeneas', aeneas, ['-backend', 'lean', llbc, '-dest', directory, '-namespace', 'LiteralSource', '-split-files']);
const template = 'Literal/FunsExternal_Template.lean';
const external = 'Literal/FunsExternal.lean';
write(external, bindBorrowedText(read(template)));
for (const section of ['Types', 'FunsExternal', 'Funs']) {
  requireProcessSuccess(checkLean(section, 'Literal/' + section + '.lean',
    ['-o', join(directory, section + '.olean')]), section);
}
report.inputs = Object.fromEntries(Object.entries({
  source, llbc, aeneas, charon, lean, emitter, checker,
  template: join(out, template), external: join(out, external), extracted: join(directory, 'Funs.lean'),
  exporter: join(stage, 'ExportAeneasScalar.olean'), scalar: join(stage, 'AeneasScalar.olean'),
}).map(([label, file]) => [label, sha(file)]));

const flags = ['--borrowed-text', '--private-product-results', '--private-str-literals'];
function exportRoots(stem, names, modes, refusal) {
  const driver = stem + '-driver.lean';
  const options = ['Literal.Funs', names.map(name => 'LiteralSource.' + name).join(','),
    stem + '.json', stem + '.lean', stem + '.json', '--closed-calls', ...modes];
  write(driver, [
    'import Literal.Funs',
    'import ExportAeneasScalar',
    'open Lean Elab Command',
    'run_cmd do',
    '  let env ← getEnv',
    '  let code ← liftIO (AeneasExport.fromEnvironment env [' + options.map(x => JSON.stringify(x)).join(', ') + '])',
    '  unless code == 0 do throwError "unexpected exporter code {code}"',
    '  logInfo "Literal export completed"',
    '',
  ].join('\n'));
  const result = checkLean(stem + '-export', driver);
  if (refusal === undefined) requireLeanSuccess(result, stem, 'Literal export completed');
  else {
    const diagnostic = requireLeanRejection(result, stem);
    assert.equal(result.stderr, '');
    assert(diagnostic.startsWith(join(out, driver) + ':4:0: error: ' + refusal));
    assert(!existsSync(join(out, stem + '.lean')) && !existsSync(join(out, stem + '.json')));
  }
}
exportRoots('disabled', ['borrowed_literal'], flags.slice(0, -1),
  'unsupported scalar expression: Lean.Expr.app\n  (Lean.Expr.app (Lean.Expr.const `Aeneas.Std.toStr [])');
exportRoots('missing-private-envelope', ['borrowed_literal'], ['--borrowed-text', '--private-str-literals'],
  'private str literals require --borrowed-text and --private-product-results');
exportRoots('missing-text-opt-in', ['borrowed_literal'], ['--private-product-results', '--private-str-literals'],
  'private str literals require --borrowed-text and --private-product-results');
exportRoots('borrowed-result', ['pass'], flags, 'public borrowed string results are outside current admission');
const stem = 'LiteralEvidence';
exportRoots(stem, ['borrowed_literal', 'empty_literal'], flags);
const certificate = read(stem + '.lean');
const bytes = read(stem + '.json');
const envelope = JSON.parse(bytes);
assert.deepEqual(Object.keys(envelope), ['private_aeneas_result']);
const unit = envelope.private_aeneas_result;
const names = ['borrowed_literal', 'empty_literal', 'pass'].map(name => 'LiteralSource.' + name);
assert.deepEqual(unit.functions.map(fn => fn.name), names);
const payload = [104, 195, 169, 34, 92, 0, 240, 159, 153, 130];
assert.deepEqual(unit.functions[0].body, ['bind', 'str', ['call', names[2], [['str_literal', payload]]],
  ['string_from_str', ['local', 0]]]);
assert.deepEqual(unit.functions[1].body, ['bind', 'str', ['call', names[2], [['str_literal', []]]],
  ['str_is_empty', ['local', 0]]]);
assert.deepEqual(unit.functions[2].body, ['ret', ['param', 0]]);
const whole = checkLean('whole', stem + '.lean', ['-o', join(out, stem + '.olean')]);
requireClosedCompletion(whole, certificate, stem, names.length);
const values = 'LiteralValues.lean';
write(values, readFileSync(join(root, 'tools/fixtures/AeneasPrivateStrLiteralValues.lean'), 'utf8'));
requireLeanSuccess(checkLean('literal-values', values), 'literal values', "'string_result_is_exact' ");

const changed = structuredClone(envelope);
changed.private_aeneas_result.functions[0].body[2][2][0][1][5] = 1;
const newLiteral = changed.private_aeneas_result.functions[0].body[2][2][0];
const term = '(String.ofList [Char.ofNat 104,Char.ofNat 233,Char.ofNat 34,Char.ofNat 92,Char.ofNat 0,Char.ofNat 128578])';
const forged = mutateProgramCertificate(certificate, 0, term, term.replace('Char.ofNat 0,', 'Char.ofNat 1,'),
  JSON.stringify(['str_literal', payload]), JSON.stringify(newLiteral));
try {
  write(stem + '.json', JSON.stringify(changed));
  const stale = requireKernelFalseClaim(checkLean('stale-literal-bytes', stem + '.lean'), 'stale literal bytes');
  assert.match(stale, /json_matches' depends on axioms: \[[^\]]*\bsorryAx\b/);
  const calleeOnly = withoutSourceProofs(forged);
  write(stem + '.lean', calleeOnly);
  requireClosedCompletion(checkLean('coherent-literal-bytes', stem + '.lean'), calleeOnly,
    'coherent wrong literal', names.length, 'callee-only');
  write(stem + '.lean', forged);
  const wrong = requireKernelFalseClaim(checkLean('wrong-literal-source', stem + '.lean'), 'wrong source literal');
  assert.match(wrong, /source_eq0' depends on axioms: \[[^\]]*\bsorryAx\b/);
  assert.match(wrong, /json_matches' depends on axioms: \[propext, Classical.choice, Quot.sound\]/);
} finally {
  write(stem + '.json', bytes);
  write(stem + '.lean', certificate);
}
write('unwrapped.json', JSON.stringify(unit));
write('manifest.json', JSON.stringify({ roots: names.slice(0, 2),
  exports: [{ name: 'borrowed_literal', function: 0 }, { name: 'empty_literal', function: 1 }],
  boundary: 'checked_rust_scalars' }));
for (const [label, tool, outputs] of [['emit', emitter, ['unexpected.mjs']], ['check', checker, []]]) {
  for (const [input, diagnostic] of [[stem, 'unknown field `private_aeneas_result`'],
    ['unwrapped', 'unsupported scalar expression']]) {
    const result = invoke(input + '-public-' + label, tool,
      ['aeneas', input + '.json', 'manifest.json', ...outputs]);
    requireLeanRejection(result, 'public literal ' + label, diagnostic);
    assert.equal(result.stdout, '');
  }
  assert(!existsSync(join(out, 'unexpected.mjs')) && !existsSync(join(out, 'unexpected.d.mts')));
}
report.artifacts = { document: sha(join(out, stem + '.json')), certificate: sha(join(out, stem + '.lean')) };
report.complete = true;
save();
console.log('Private Rust borrowed literal source, callee, exact UTF-8 bytes, mismatch and public refusal checks passed.');
