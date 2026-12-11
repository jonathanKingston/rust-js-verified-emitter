// Check the original imported mount's bounded listener/return tail.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

assert.equal(process.argv.length, 7,
  'usage: aeneas_mount_listeners.mjs LEAN LEAN_PATH_FILE CHECKED_TODODOM LLBC BINDINGS');
const [lean, imports, browser, llbc, bindings] = process.argv.slice(2).map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-mount-listeners-'));
const read = path => readFileSync(path, 'utf8');
const json = path => JSON.parse(read(path));
const stamp = path => {
  const bytes = readFileSync(path);
  return {sha256: createHash('sha256').update(bytes).digest('hex'), bytes: bytes.length};
};
const accepted = json(join(browser, 'accepted.json'));
const generation = join(browser, 'input-manifest.json');
assert.equal(accepted.complete, true);
assert.equal(stamp(generation).sha256, accepted.manifest);
assert.equal(json(generation).input, stamp(llbc).sha256);
const leanStamp = stamp(join(browser, 'TodoDom.lean'));
const objectStamp = stamp(join(browser, 'TodoDom.olean'));
assert.equal(leanStamp.sha256, accepted.generated);
assert.equal(objectStamp.sha256, accepted.objects.TodoDom);
const artifacts = {lean: leanStamp, leanObject: objectStamp, llbc: stamp(llbc), bindings: stamp(bindings)};
const table = json(bindings);
assert.deepEqual(table.imports.dom_listen, ['./dom-checked.mjs', 'dom_listen']);
assert.deepEqual(table.host_signatures.dom_listen, [['u32','text','u32'],'u32']);
writeFileSync(join(out, 'artifacts.json'), JSON.stringify(artifacts));
const env = {...process.env, LEAN_PATH: [out, browser, read(imports).trim()].join(delimiter),
  AENEAS_MOUNT_ARTIFACTS: join(out,'artifacts.json'), AENEAS_MOUNT_LISTENERS: join(out,'listeners.json')};
const report = {complete: false, artifacts, checks: []};
function invoke(label, relative, compile = false, extra = {}) {
  const target = join(out, relative.split('/').at(-1));
  writeFileSync(target, read(join(root,relative)));
  const args = ['-j1','-M4096','-DElab.async=false','-DwarningAsError=true','--root='+out];
  if (compile) args.push('-o', target.replace(/\.lean$/,'.olean'));
  args.push(target);
  const result = spawnSync(lean, args, {cwd:out, env:{...env,...extra},encoding:'utf8',timeout:30000});
  writeFileSync(join(out,label+'.stdout'),result.stdout ?? '');
  writeFileSync(join(out,label+'.stderr'),result.stderr ?? '');
  report.checks.push({label,args,status:result.status,signal:result.signal,error:result.error?.message});
  writeFileSync(join(out,'report.json'),JSON.stringify(report,null,2)+'\n');
  return result;
}
const fixture = 'tools/fixtures/AeneasMountListenersReplay.lean';
const lemma = 'Checked original mount registrations, appends, and App return';
requireProcessSuccess(invoke('extractor','proof/AeneasMountListeners.lean',true),'mount listener source checker');
requireLeanSuccess(invoke('emit',fixture,false,{AENEAS_MOUNT_MODE:'emit'}),'mount listener witness',lemma);
requireLeanSuccess(invoke('replay',fixture,false,{AENEAS_MOUNT_MODE:'replay'}),'mount listener exact replay',lemma);
const observed = json(join(out,'listeners.json'));
assert.equal(observed.steps.length,7);
assert.equal(observed.steps.filter(entry=>entry.window).length,1);
const forged = structuredClone(observed);
forged.steps[1].action = 7;
const bad = join(out,'altered-action.json');
writeFileSync(bad,JSON.stringify(forged));
assert.match(requireLeanRejection(invoke('altered-action',fixture,false,{
  AENEAS_MOUNT_MODE:'replay', AENEAS_MOUNT_LISTENERS:bad,
}),'altered listener action'),/differs from exact checked bytes/);
assert.match(requireLeanRejection(invoke('wrong-window',fixture,false,{
  AENEAS_MOUNT_MODE:'wrong-window',
}),'substituted window wrapper'),/listener wrapper argument count differs/);
report.complete = true;
report.listeners = stamp(join(out,'listeners.json'));
writeFileSync(join(out,'report.json'),JSON.stringify(report,null,2)+'\n');
console.log('Replayed the original mount listener and App return schedule.');
console.log(out);
