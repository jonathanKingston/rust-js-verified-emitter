// Certify the original Change-to-Apply source role against its exact inputs.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtempSync, readFileSync, renameSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireLeanSuccess } from './lean_rejection.mjs';

assert.equal(process.argv.length, 10,
  'usage: node tools/aeneas_todo_change_apply.mjs LEAN LEAN_PATH_FILE LINKED LLBC BINDINGS CHANGE_RECEIPT DISPATCH_DIR SET_ALL_DIR');
const [lean, imports, linked, llbc, bindings, change, dispatch, setAll] = process.argv.slice(2).map(path => resolve(path));
const json = path => JSON.parse(readFileSync(path, 'utf8'));
const stamp = path => {
  const bytes = readFileSync(path);
  return { sha256: createHash('sha256').update(bytes).digest('hex'), bytes: bytes.length };
};
const stamps = () => ({
  lean: stamp(join(linked, 'TodoDomLinked.lean')), leanObject: stamp(join(linked, 'TodoDomLinked.olean')),
  llbc: stamp(llbc), bindings: stamp(bindings),
});
const artifacts = stamps();
const prior = json(change);
assert.equal(prior.complete, true);
assert.deepEqual(prior.artifacts, artifacts);
const { path: originalChange, ...priorStamp } = prior.witness;
assert.deepEqual(stamp(originalChange), priorStamp);
const out = mkdtempSync(join(tmpdir(), 'aeneas-change-apply-'));
console.log(out);
const env = { ...process.env, LEAN_PATH: [
  out, linked, dirname(change), dispatch, setAll, readFileSync(imports, 'utf8').trim(),
].join(delimiter) };
function check(name, expected, compile = true) {
  const file = join(out, name + '.lean');
  const args = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
  if (compile) args.push('-o', name + '.olean');
  const result = spawnSync(lean, [...args, file], { cwd: out, env, encoding: 'utf8', timeout: 30_000 });
  writeFileSync(join(out, name + '.stdout'), result.stdout ?? '');
  writeFileSync(join(out, name + '.stderr'), result.stderr ?? '');
  return requireLeanSuccess(result, name, expected);
}

const checks = {
  AeneasTodoMountRead: 'Checked the original mount storage read and exact key bytes',
  AeneasTodoSnapshotCodec: 'Checked the snapshot codec against the retained mount storage result type',
  AeneasTodoApplyWrite: 'Checked original apply and authorized storage write signature',
  AeneasTodoChangeApply: 'Checked the original Change continuation and the exact Apply role',
};
const proofSources = [];
for (const [name, completion] of Object.entries(checks)) {
  const fixture = fileURLToPath(new URL(`./fixtures/${name}.lean`, import.meta.url));
  // Select the same linked declarations already used by the certified Change
  // source. The extraction itself is an input and is never rewritten.
  writeFileSync(join(out, name + '.lean'), readFileSync(fixture, 'utf8').replace(/^import TodoDom$/m, 'import TodoDomLinked'));
  check(name, completion);
  proofSources.push({ path: fixture, ...stamp(fixture) });
}
const role = json(join(out, 'apply-role.json'));
const head = `{"role":${JSON.stringify(role)},"artifacts":`;
const body = JSON.stringify(artifacts);
const candidate = join(out, 'apply-candidate.json');
writeFileSync(candidate, JSON.stringify({ role, artifacts }) + '\n');
const document = readFileSync(candidate);
const from = Buffer.byteLength(head);
const to = from + Buffer.byteLength(body);
const parts = [document.subarray(0, from), document.subarray(from, to), document.subarray(to)]
  .map((bytes, index) => {
    const path = join(out, `part-${index}.json-fragment`);
    writeFileSync(path, bytes);
    return path;
  });
const include = parts.map(path => `include_str ${JSON.stringify(path)}`).join(', ');
const certificate = join(out, 'ApplyRoleBytes.lean');
writeFileSync(certificate, [
  'import AeneasTodoChangeApply',
  'open AeneasTodoChangeApply',
  `def supplied : String × String × String := (${include})`,
  `theorem parts_match : witnessParts ${JSON.stringify(body)} = supplied := by rfl`,
  `theorem apply_role_bytes : witnessDocument ${JSON.stringify(body)} = AeneasTodoLiveSetAll.joinParts supplied :=`,
  '  congrArg AeneasTodoLiveSetAll.joinParts parts_match',
  '#print axioms apply_role_bytes',
  '',
].join('\n'));
check('ApplyRoleBytes', "'apply_role_bytes'", false);
assert.deepEqual(Buffer.concat(parts.map(path => readFileSync(path))), document);
assert.deepEqual(readFileSync(candidate), document);
assert.deepEqual(stamps(), artifacts);
const witness = join(out, 'change-apply-witness.json');
renameSync(candidate, witness);
writeFileSync(join(out, 'report.json'), JSON.stringify({
  complete: true, artifacts, witness: { path: witness, ...stamp(witness) },
  change: stamp(change), proofSources, certificate: stamp(certificate), fragments: parts.map(stamp),
}, null, 2) + '\n');
