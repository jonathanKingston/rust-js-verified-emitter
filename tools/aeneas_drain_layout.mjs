// Check the full Aeneas App declaration layout against the same imported
// source that produced the allowlisted drain witness.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

assert.equal(process.argv.length, 6,
  'usage: aeneas_drain_layout.mjs LEAN LEAN_PATH_FILE CHECKED_TODODOM DRAIN_WITNESS_REPLAY');
const [lean, imports, browser, previous] = process.argv.slice(2).map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-drain-layout-'));
const json = path => JSON.parse(readFileSync(path, 'utf8'));
const sha = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const accepted = json(join(browser, 'accepted.json'));
const witness = json(join(previous, 'report.json'));
assert.equal(accepted.complete, true);
assert.equal(witness.complete, true);
assert.equal(witness.witness.sha256, sha(join(previous, 'witness.json')));
assert.equal(witness.provenance.sha256, sha(join(previous, 'live-provenance.json')));
assert.equal(witness.artifacts.lean.sha256, accepted.generated);
assert.equal(witness.artifacts.leanObject.sha256, accepted.objects.TodoDom);
assert.equal(sha(join(browser, 'TodoDom.lean')), accepted.generated);
assert.equal(sha(join(browser, 'TodoDom.olean')), accepted.objects.TodoDom);

const driver = 'tools/fixtures/AeneasDrainLayoutReplay.lean';
const stage = {
  ...process.env,
  LEAN_PATH: [out, browser, readFileSync(imports, 'utf8').trim()].join(delimiter),
  AENEAS_DRAIN_ARTIFACTS: join(previous, 'artifacts.json'),
  AENEAS_DRAIN_WITNESS: join(previous, 'witness.json'),
  AENEAS_DRAIN_LAYOUT: join(out, 'layout.json'),
};
const report = {
  complete: false,
  witness: witness.witness.sha256,
  provenance: witness.provenance.sha256,
  artifacts: witness.artifacts,
  checks: [],
};
function run(label, relative, compile = false, extra = {}) {
  const name = relative.split('/').at(-1);
  const dest = join(out, name);
  writeFileSync(dest, readFileSync(join(root, relative)));
  const args = ['-j1','-M4096','-DElab.async=false','-DwarningAsError=true','--root='+out];
  if (compile) args.push('-o',dest.replace(/\.lean$/,'.olean'));
  args.push(dest);
  const result = spawnSync(lean,args,{cwd:out,env:{...stage,...extra},timeout:30000,encoding:'utf8'});
  writeFileSync(join(out,label+'.stdout'),result.stdout ?? '');
  writeFileSync(join(out,label+'.stderr'),result.stderr ?? '');
  report.checks.push({label,args,status:result.status,signal:result.signal,error:result.error?.message});
  writeFileSync(join(out,'report.json'),JSON.stringify(report,null,2)+'\n');
  return result;
}
for (const source of ['AeneasVectorRemoveBinding','AeneasDrainWitness','AeneasDrainLayout']) {
  requireProcessSuccess(run(source,'proof/'+source+'.lean',true),source);
}
requireLeanSuccess(run('source-equations','tools/fixtures/AeneasTodoUnmount.lean',true),
  'source equations','Checked original Vec::remove and dom_unlisten opacity');
requireLeanSuccess(run('check-original-witness','tools/fixtures/AeneasDrainWitnessReplay.lean',false,{AENEAS_DRAIN_MODE:'check'}),
  'original source witness','Checked actual Aeneas drain source, loop, body, and authorized removed-row host');
const ledger = 'Checked actual Aeneas drain public declaration layout';
requireLeanSuccess(run('emit',driver,false,{AENEAS_DRAIN_MODE:'emit'}),'emit guard layout',ledger);
requireLeanSuccess(run('replay',driver,false,{AENEAS_DRAIN_MODE:'check'}),'replay exact guard layout',ledger);
const forged = json(join(out,'layout.json'));
forged.record.nominal = 'Forged.App';
const target = join(out,'forged.json');
writeFileSync(target,JSON.stringify(forged));
assert.match(requireLeanRejection(run('forged-nominal',driver,false,{
  AENEAS_DRAIN_MODE:'check',
  AENEAS_DRAIN_LAYOUT:target,
}),'forged functional layout'),/Aeneas drain public layout differs from exact checked bytes/);
report.complete = true;
report.layout = sha(join(out,'layout.json'));
writeFileSync(join(out,'report.json'),JSON.stringify(report,null,2)+'\n');
console.log('Replayed the exact Aeneas App declaration layout.');
console.log(out);
