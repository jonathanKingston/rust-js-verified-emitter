// Additional opt-in proof check. Run after the existing ScannerValidation stage
// in its Lean environment, against the same file as the LLBC unit history gate.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {
  requireKernelFalseClaim, requireLeanRejection, requireLeanSuccess, requireProcessSuccess,
} from './lean_rejection.mjs';
import {
  scannerCases, observeScanner, checkScannerBoundary, checkScannerChangingLength,
} from './scanner_unit_cases.mjs';

const args = process.argv.slice(2);
if (args.length !== 4) {
  throw Error('usage: test_shared_scanner.mjs NATIVE SHARED.mjs LEGACY.mjs NEW_OUTPUT');
}
const [native, shared, legacy, output] = args.map(name => path.resolve(name));
const proof = fileURLToPath(new URL('../proof/', import.meta.url));
const local = name => path.join(output, name);
const source = name => path.join(proof, name + '.lean');
const bytes = fs.readFileSync(shared);
fs.mkdirSync(output);
const staged = local('scanner-unit-llbc.mjs');
fs.writeFileSync(staged, bytes, {flag: 'wx'});
const env = {...process.env, LEAN_PATH: [output, process.env.LEAN_PATH].filter(Boolean).join(path.delimiter)};
function lean(...argv) {
  return spawnSync('lean', ['-j1', '-M8192', '-DElab.async=false', '-DwarningAsError=true', ...argv],
    {env, encoding: 'utf8', timeout: 300_000});
}
function compile(name, theorems = []) {
  const exact = name === 'SharedScannerBytes';
  const file = exact ? local(name + '.lean') : source(name);
  if (exact) fs.copyFileSync(source(name), file);
  const object = local(name + '.olean');
  const result = lean(...(exact ? ['-s262144'] : []), '--root=' + path.dirname(file), '-o', object, file);
  requireProcessSuccess(result, name);
  assert(fs.statSync(object).size > 0);
  for (const theorem of theorems) {
    requireLeanSuccess(result, name, "'" + theorem + "' depends on axioms:");
  }
  process.stdout.write(result.stdout);
}

compile('JsDispatch');
compile('JsDispatchText');
compile('SharedScanner', ['SharedScanner.expected_scan']);
const preflight = file => lean('--run', source('ValidateSharedScannerMain'), file);
requireLeanSuccess(preflight(staged), 'shared scanner', 'Shared scanner preflight matched.');
compile('SharedScannerBytes', ['SharedScannerArtifact.bytes_match', 'SharedScannerArtifact.scan_implements_spec']);
compile('SharedScannerArtifact', ['scan_rejects', 'scan_implements_model', 'scan_bounded',
  'stream_implements_spec', 'stream_counts_markers'].map(name => 'SharedScannerArtifact.' + name));

// Re-import the already checked literal. This bypasses the binary preflight
// and forces a fresh include_str for every stale-file challenge.
const current = local('Current.lean');
fs.writeFileSync(current, `import SharedScannerBytes
open SharedScannerArtifact
def current := include_str "current.mjs"
theorem unchanged : javascript = current := by rfl
#print axioms unchanged
`);
const challenge = local('current.mjs');
fs.writeFileSync(challenge, bytes);
requireLeanSuccess(lean(current), 'unchanged positive', "'unchanged' does not depend on any axioms");
function rejectBytes(label) {
  const refused = preflight(challenge);
  const reason = 'Shared scanner bytes differ from the canonical dispatch text.';
  requireLeanRejection(refused, label, reason);
  assert.equal(refused.stdout, '');
  assert.equal(refused.stderr, reason + '\n');
}
const edits = [
  ['byte guard', '$s248_argument.length > 0xffffffff', '$s248_argument.length >= 0xffffffff'],
  ['scalar guard', '$s1_value > 0xffffffff', '$s1_value > 0xfffffffe'],
  ['guard order', '$s0_checkU32($s249_argument);\n\t$s0_checkU32($s250_argument);',
    '$s0_checkU32($s250_argument);\n\t$s0_checkU32($s249_argument);'],
  ['add guard', '$s9_sum > 0xffffffff', '$s9_sum >= 0xffffffff'],
  ['loop bound', '$s228_value < $s230_value', '$s228_value <= $s230_value'],
  ['BigInt guard', '$s198_byteIndex >= 4294967295n', '$s198_byteIndex > 4294967295n'],
  ['index cap', '$s198_byteIndex >= 0xffffffff', '$s198_byteIndex >= $s197_value.length'],
  ['byte read', '$s197_value[$s198_byteIndex]', '$s197_value[$s189_argument]'],
  ['offset write', '$s203_value = $s202_value', '$s203_value = $s191_argument'],
  ['phase write', '$s127_value = $s126_value', '$s127_value = $s116_argument'],
  ['heading write', '$s101_value = $s100_value', '$s101_value = $s90_argument'],
  ['incoming slots', '$s233_argument,\n\t\t\t\t$s234_argument,', '$s234_argument,\n\t\t\t\t$s233_argument,'],
  ['back edge', '$s14_state = 3;', '$s14_state = 1;'],
  ['false edge', '$s14_state = 5;', '$s14_state = 4;'],
  ['continue', '$s14_state = 8;\n\t\t\t\tcontinue;', '$s14_state = 8;\n\t\t\t\tbreak;'],
  ['byte test', '$s40_value = 35;', '$s40_value = 36;'],
  ['return field', '["headings"]: $s5_record[1]', '["headings"]: $s5_record[0]'],
  ['export', 'as scan };', 'as scanner };'],
  ['trailing byte', 'as scan };\n', 'as scan };\n '],
];
const text = bytes.toString('utf8');
for (const [label, from, to] of edits) {
  assert.equal(text.split(from).length, 2, label + ' must match exactly once');
  const changed = text.replace(from, () => to);
  assert.notEqual(changed, text);
  fs.writeFileSync(challenge, changed);
  rejectBytes(label);
  const stale = requireKernelFalseClaim(lean(current), label + ' stale certificate');
  assert.equal(stale.split('error:').length, 2);
  assert.match(stale, /Current\.lean:4:\d+: error: Tactic .rfl. failed/);
  assert.match(stale, /⊢ javascript = current/);
}
// An invalid UTF-8 byte must fail on the raw input, before include_str.
fs.writeFileSync(challenge, Buffer.concat([bytes, Buffer.of(0xff)]));
rejectBytes('invalid UTF-8');
fs.writeFileSync(challenge, bytes);
console.log(`${edits.length} mutations rejected by preflight and independent stale-byte checks. Invalid UTF-8 refused.`);

// Ordinary-property behaviour lies outside the stable-view proof. Pin the
// observed order independently, including errors that must retain identity.
function checkOrder(scan) {
  const first = scan(Uint8Array.of(35), 0, 0);
  const second = scan(Uint8Array.of(32), first.phase, first.headings);
  assert.notEqual(first, second);
  assert.deepEqual(first, {phase: 1, headings: 0});
  assert.deepEqual(second, {phase: 2, headings: 1});

  const marker = Error('unexpected access');
  const events = [];
  let failAt = 1;
  const view = Object.create(Uint8Array.prototype, {
    length: {get() {
      events.push('length');
      if (events.length === failAt) throw marker;
      return 2;
    }},
    0: {get() { events.push(0); return 35; }},
    1: {get() { events.push(1); return 32; }},
  });
  assert.throws(() => scan(view, -1, -1), e => e === marker);
  assert.deepEqual(events.splice(0), ['length']);
  failAt = 2;
  assert.throws(() => scan(view, 0, -1), RangeError);
  assert.deepEqual(events.splice(0), ['length']);
  // A heading overflow must win over a throwing next length getter.
  failAt = 6;
  assert.throws(() => scan(view, 0, 0xffffffff), e => e.constructor === Error && e.message === 'Rust panic');
  assert.deepEqual(events.splice(0), ['length', 'length', 0, 'length', 1]);
  assert.throws(() => scan(view, 0, 0), e => e === marker);
  assert.deepEqual(events.splice(0), ['length', 'length', 0, 'length', 1, 'length']);
}

assert.deepEqual(fs.readFileSync(shared), bytes);
assert.deepEqual(fs.readFileSync(staged), bytes);
const {scan} = await import(pathToFileURL(staged));
const {scan: original} = await import(pathToFileURL(legacy));
const cases = scannerCases();
const input = cases.map(({phase, headings, chunks}) =>
  [phase, headings, ...chunks.map(chunk => Buffer.from(chunk).toString('hex') || '-')].join(' ')).join('\n') + '\n';
const oracle = spawnSync(native, [], {encoding: 'utf8', input, timeout: 60_000});
requireProcessSuccess(oracle, 'native scanner histories');
const expected = oracle.stdout.trimEnd().split('\n');
assert.equal(expected.length, cases.length);
for (const implementation of [scan, original]) {
  for (const [i, history] of cases.entries()) {
    assert.equal(observeScanner(implementation, history), expected[i], 'native history ' + i);
  }
  checkScannerBoundary(implementation, assert);
  checkOrder(implementation);
}
const controls = checkScannerChangingLength(scan, original, assert);
assert.deepEqual(fs.readFileSync(shared), bytes);
assert.deepEqual(fs.readFileSync(staged), bytes);
console.log(`${cases.length} native histories, ${controls} changing lengths, guard and failure order passed.`);
console.log(`Checked ${bytes.length} bytes, SHA-256 ${createHash('sha256').update(bytes).digest('hex')}`);
