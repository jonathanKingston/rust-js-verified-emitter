import assert from 'node:assert/strict';
import {test} from 'node:test';
import {forgeReference, planClosedReplay, replayTimeout, requireForgedWhole} from './aeneas_staged_replay.mjs';

test('only complete byte equalities get the longer process deadline', () => {
  assert.equal(replayTimeout('ordinary'), 300_000);
  assert.equal(replayTimeout('whole'), 600_000);
  assert.equal(replayTimeout('forged'), replayTimeout('whole'));
  assert.throws(() => replayTimeout('unknown'), /Unknown replay stage/);
});

const options = 'set_option Aeneas.customDoElab false\nset_option maxRecDepth 32768\n' +
  'set_option maxHeartbeats 4000000\nopen Aeneas Aeneas.Std AeneasScalar\n';
const header = 'import Source\nimport AeneasEncoding\n' + options + 'namespace AeneasCallsArtifact\n';
const codecs = 'theorem decoder_sound : True := by trivial\n';
const programs = [0, 1].map(i => 'def program' + i + ' : Tree := (.ret .unit)\n').join('');
const resolver = 'noncomputable def callDecoder0 : CallResolver\n  | _, _ => .fail .undef\n';
const sourceClaims = [0, 1].map(i =>
  'theorem callee_eq' + i + ' : True := by trivial\n#print axioms callee_eq' + i + '\n' +
  'theorem loopStep_eq' + i + ' : True := by trivial\n' +
  'theorem source_eq' + i + ' : True := by trivial\n#print axioms source_eq' + i + '\n');
const byteChunks = [
  'theorem bytes_chunk0 : encodeExpr .unit = "unit" := by rfl\n' +
  'theorem bytes_chunk1 : encode (.ret .unit) = "ret" := by\n  byte_node encode_ret_bytes [bytes_chunk0]\n',
  'theorem bytes_chunk2 : encode (.ret .unit) = "ret" := by rfl\n',
];
const byteClaims = [1, 2].map((root, i) =>
  'theorem program_bytes' + i + ' : encode program' + i +
  ' = "ret" := by simpa only [program' + i + '] using bytes_chunk' + root + '\n');
const whole = 'theorem source_target_bytes : True := by trivial\n' +
  'theorem json_matches : "ret" = include_str "source.json" := by\n  byte_string_prepare\n  byte_string_finish\n' +
  'end AeneasCallsArtifact\n#print axioms AeneasCallsArtifact.json_matches\n';
const certificate = header + codecs + programs + resolver + sourceClaims.join('') +
  byteChunks.join('') + byteClaims.join('') + whole;

test('split replay retains every declaration and the full original JSON proof', () => {
  const plan = planClosedReplay(certificate, 2, 'source.json');
  assert.deepEqual(plan.map(stage => stage.name), ['ReplayCodecs', 'ReplayPrograms', 'ReplayResolver',
    'ReplaySource0', 'ReplayBytes0', 'ReplaySource1', 'ReplayBytes1', 'ReplayWhole']);
  assert.deepEqual(plan.map(stage => stage.contents), [codecs, programs, resolver, sourceClaims[0],
    byteChunks[0] + byteClaims[0], sourceClaims[1], byteChunks[1] + byteClaims[1], whole]);
  assert.deepEqual(plan.map(stage => stage.needs), [[], ['ReplayCodecs'], ['ReplayPrograms'],
    ['ReplayResolver'], ['ReplayPrograms'], ['ReplayResolver'], ['ReplayPrograms'], ['ReplayBytes0', 'ReplayBytes1']]);
  assert(plan[3].text.includes(options));
  assert(plan.at(-1).text.startsWith('import ReplayBytes0\nimport ReplayBytes1\n'));
  assert(plan.at(-1).text.includes('set_option maxRecDepth 262144\nset_option maxHeartbeats 16000000\n'));
  assert(plan.at(-1).text.endsWith(whole));
});

test('invalid claim inventory or changed staging format fails closed', () => {
  for (const drift of [
    certificate.replace('theorem source_eq1', 'theorem other'),
    certificate.replace('theorem callee_eq1', 'theorem callee_eq0'),
    certificate.replace('#print axioms callee_eq1\n', ''),
    certificate.replace('#print axioms source_eq0\n', ''),
    certificate.replace('using bytes_chunk2', 'using bytes_chunk1'),
    certificate.replace('[bytes_chunk0]', '[bytes_chunk2]'),
    certificate.replace('def program1', 'def program0'),
    certificate.replace('theorem json_matches', 'theorem other'),
    certificate.replace(' = include_str "source.json"', ' = include_str "../source.json"'),
    certificate.replace('set_option maxRecDepth 32768', 'set_option maxRecDepth 42'),
    certificate.replace(byteClaims[1], 'theorem wouldBeOmitted : True := by trivial\n' + byteClaims[1]),
  ]) assert.throws(() => planClosedReplay(drift, 2, 'source.json'));
  assert.throws(() => planClosedReplay(certificate, 1, 'source.json'));
  assert.throws(() => planClosedReplay(certificate, 2, 'other.json'));
});

test('document negative changes exactly one byte of a copy', () => {
  const source = Buffer.from('{"private_aeneas_result":{"version":1,"functions":[]}}\n');
  const forged = forgeReference(source);
  assert.equal(forged.before, 0x31);
  assert.equal(forged.after, 0x32);
  assert.equal(forged.bytes.length, source.length);
  assert.deepEqual([...source].flatMap((byte, i) => byte === forged.bytes[i] ? [] : [i]), [forged.offset]);
  assert.equal(source.toString(), '{"private_aeneas_result":{"version":1,"functions":[]}}\n');
});

test('whole negative requires equality rejection at the original whole proof and no object', () => {
  const file = '/tmp/ReplayWhole.lean', line = 100;
  const correct = {status: 1, signal: null, stderr: '', stdout: file + ':' + line +
    ':2: error: Tactic \x60rfl\x60 failed: equality lhs\n'};
  requireForgedWhole(correct, file, line, false);
  for (const change of [{status: 0}, {status: 137}, {signal: 'SIGABRT'}, {error: new Error('spawn failure')},
    {status: null, signal: 'SIGTERM', error: new Error('spawnSync /bin/sh ETIMEDOUT')},
    {error: new Error('spawnSync /bin/sh ETIMEDOUT')}, {signal: 'SIGTERM'},
    {stderr: 'out-of-memory'}, {stdout: correct.stdout.replace(':100:', ':99:')},
    {stdout: correct.stdout.replace('equality lhs', 'equality lhs\nmaximum recursion depth has been reached')},
    {stdout: file + ':100:2: error: type mismatch\n'}]) {
    assert.throws(() => requireForgedWhole({...correct, ...change}, file, line, false));
  }
  assert.throws(() => requireForgedWhole(correct, file, line, true));
});
