// Generate the trusted replay input for the standalone set-all target adapter.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

assert.equal(process.argv.length, 7,
  'usage: node tools/aeneas_todo_live_set_all.mjs LEAN LEAN_PATH_FILE LINKED_TODODOM LLBC CAPTURED_INDEX_RECEIPT');
const [lean, imports, linked, llbc, previous] = process.argv.slice(2).map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-live-set-all-'));
console.log(out);
const json = path => JSON.parse(readFileSync(path, 'utf8'));
function stamp(path) {
  const content = readFileSync(path);
  return { sha256: createHash('sha256').update(content).digest('hex'), bytes: content.length };
}
const receipt = json(previous);
assert.equal(receipt.complete, true);
const artifacts = { lean: join(linked, 'TodoDomLinked.lean'), leanObject: join(linked, 'TodoDomLinked.olean'), llbc };
for (const path of Object.values(artifacts)) {
  assert.equal(stamp(path).sha256, receipt.inputs.find(input => input.path === path)?.sha256);
}
const inputs = Object.fromEntries(Object.entries(artifacts).map(([label, path]) => [label, stamp(path)]));
const report = { complete: false, prior: stamp(previous), artifacts: inputs, checks: [] };
const save = () => writeFileSync(join(out, 'report.json'), JSON.stringify(report, null, 2) + '\n');
const env = { ...process.env, LEAN_PATH: [out, linked, dirname(previous), readFileSync(imports, 'utf8').trim()].join(delimiter) };
for (const name of ['AeneasVectorRemoveBinding', 'AeneasDrainWitness', 'AeneasDrainLayout', 'AeneasTodoLiveSetAll']) {
  const dir = name === 'AeneasTodoLiveSetAll' ? 'tools/fixtures' : 'proof';
  const path = join(root, dir, name + '.lean');
  writeFileSync(join(out, name + '.lean'), readFileSync(path));
  const args = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out,
    '-o', name + '.olean', name + '.lean'];
  const result = spawnSync(lean, args, { cwd: out, env, timeout: 30_000, encoding: 'utf8' });
  writeFileSync(join(out, name + '.stdout'), result.stdout ?? '');
  writeFileSync(join(out, name + '.stderr'), result.stderr ?? '');
  report.checks.push({ name, source: stamp(path), status: result.status, signal: result.signal, error: result.error?.message });
  save();
  if (name === 'AeneasTodoLiveSetAll') {
    requireLeanSuccess(result, name, 'Checked the set-all entry and its live Model layout');
    assert(result.stdout.includes("'AeneasTodoLiveSetAll.original_set_all_entry'"));
  } else requireProcessSuccess(result, name);
}
const roles = json(join(out, 'roles.json'));
const output = join(out, 'set-all-witness.json');
writeFileSync(output, JSON.stringify({ ...roles, artifacts: inputs }) + '\n');
report.witness = stamp(output);
report.complete = true;
save();
console.log('Checked the original set-all entry and emitted trusted nominal roles.');
