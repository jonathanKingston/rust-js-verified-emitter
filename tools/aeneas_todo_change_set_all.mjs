// Replay the original Change call-site theorem against the same Set All and
// event-dispatch source objects before supplying the private binding evidence.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtempSync, readFileSync, renameSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireLeanSuccess } from './lean_rejection.mjs';

assert.equal(process.argv.length, 9,
  'usage: node tools/aeneas_todo_change_set_all.mjs LEAN LEAN_PATH_FILE LINKED LLBC BINDINGS DISPATCH_RECEIPT SET_ALL_RECEIPT');
const [lean, imports, linked, llbc, bindings, dispatch, setAll] = process.argv.slice(2).map(path => resolve(path));
const json = path => JSON.parse(readFileSync(path, 'utf8'));
const out = mkdtempSync(join(tmpdir(), 'aeneas-change-set-all-'));
console.log(out);
const stamp = path => {
  const bytes = readFileSync(path);
  return { sha256: createHash('sha256').update(bytes).digest('hex'), bytes: bytes.length };
};
const sources = { lean: join(linked, 'TodoDomLinked.lean'), leanObject: join(linked, 'TodoDomLinked.olean'), llbc };
const stamps = () => Object.fromEntries(Object.entries(sources).map(([key, path]) => [key, stamp(path)]));
const original = stamps();
for (const [receipt, artifact] of [[dispatch, 'event-prefix-witness.json'], [setAll, 'set-all-witness.json']]) {
  const prior = json(receipt);
  assert.equal(prior.complete, true);
  assert.deepEqual(prior.artifacts, original);
  const { sha256, bytes } = prior.witness;
  assert.deepEqual(stamp(join(dirname(receipt), artifact)), { sha256, bytes });
}
const artifacts = { ...original, bindings: stamp(bindings) };
const env = {
  ...process.env,
  LEAN_PATH: [out, linked, dirname(dispatch), dirname(setAll), readFileSync(imports, 'utf8').trim()].join(delimiter),
};
function check(name, expected, compile = false) {
  const args = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
  if (compile) args.push('-o', name + '.olean');
  const result = spawnSync(lean, [...args, join(out, name + '.lean')], { cwd: out, env, encoding: 'utf8', timeout: 30_000 });
  writeFileSync(join(out, name + '.stdout'), result.stdout ?? '');
  writeFileSync(join(out, name + '.stderr'), result.stderr ?? '');
  return requireLeanSuccess(result, name, expected);
}
const fixture = fileURLToPath(new URL('./fixtures/AeneasTodoChangeSetAll.lean', import.meta.url));
writeFileSync(join(out, 'AeneasTodoChangeSetAll.lean'), readFileSync(fixture));
const checked = check('AeneasTodoChangeSetAll', 'Checked the unchanged Change selector and Set All callee', true);
assert(checked.includes("'AeneasTodoChangeSetAll.selected_source' depends on axioms"));

const role = json(join(out, 'change-roles.json'));
const candidate = join(out, 'change-set-all-candidate.json');
writeFileSync(candidate, JSON.stringify({ role, artifacts }) + '\n');
const document = readFileSync(candidate);
const serialized = JSON.stringify(artifacts);
const offset = Buffer.byteLength(`{"role":${JSON.stringify(role)},"artifacts":`);
const end = offset + Buffer.byteLength(serialized);
const paths = [document.subarray(0, offset), document.subarray(offset, end), document.subarray(end)]
  .map((part, index) => {
    const path = join(out, `part-${index}.json-fragment`);
    writeFileSync(path, part);
    return path;
  });
const included = paths.map(path => `include_str ${JSON.stringify(path)}`).join(', ');
const certificate = join(out, 'ChangeSiteBytes.lean');
writeFileSync(certificate, [
  'import AeneasTodoChangeSetAll',
  'open AeneasTodoChangeSetAll',
  `def suppliedParts : String × String × String := (${included})`,
  `theorem parts_match : witnessParts ${JSON.stringify(serialized)} = suppliedParts := by rfl`,
  `theorem site_bytes_match : witnessDocument ${JSON.stringify(serialized)} = AeneasTodoLiveSetAll.joinParts suppliedParts :=`,
  '  congrArg AeneasTodoLiveSetAll.joinParts parts_match',
  '#print axioms site_bytes_match',
  '',
].join('\n'));
check('ChangeSiteBytes', "'site_bytes_match'");
assert.deepEqual(Buffer.concat(paths.map(path => readFileSync(path))), document);
assert.deepEqual(readFileSync(candidate), document);
assert.deepEqual({ ...stamps(), bindings: stamp(bindings) }, artifacts);
const witness = join(out, 'change-set-all-witness.json');
renameSync(candidate, witness);
writeFileSync(join(out, 'report.json'), JSON.stringify({
  complete: true, artifacts, witness: { path: witness, ...stamp(witness) }, source: stamp(fixture),
  dispatch: stamp(dispatch), setAll: stamp(setAll), fragments: paths.map(stamp), certificate: stamp(certificate),
}, null, 2) + '\n');
