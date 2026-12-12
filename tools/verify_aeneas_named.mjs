// Recreate the proof-only named callback projection from a clean Charon run.
// The JSON import is deliberately still opaque at this dependency checkpoint.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { delimiter, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseChecked, project, repair } from './aeneas_callback_projection.mjs';
import { requireKernelFalseClaim, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const root = fileURLToPath(new URL('..', import.meta.url));
const [stage, bundle, lean, target] = process.argv.slice(2).map(p => resolve(p));
const dir = join(stage, 'functional-named');
mkdirSync(dir);
const scoped = join(stage,'revised-named-source','todo-dom.llbc');
const bindings = join(stage,'dom-bindings.json');
const planFile = join(dir,'plan.json');
const proof = join(root,'proof','AeneasNamedCallbacks.lean');
const read = p => readFileSync(p);
const stamp = p => createHash('sha256').update(read(p)).digest('hex');
const write = (file,data) => writeFileSync(file,data,{flag:'wx'});
const original = parseChecked(read(scoped));
const baseline = [scoped, bindings, proof].map(stamp);
function run(label, cwd, program, args, env = {}, negative = false) {
  const result = spawnSync(program,args,{cwd,encoding:'utf8',timeout:300_000,maxBuffer:8*1024*1024,
    env:{...process.env,ELAN_TOOLCHAIN:read(join(root,'lean-toolchain')).toString().trim(),...env}});
  write(join(dir,label+'.log'),String(result.stdout)+'\n'+String(result.stderr));
  if (negative) return result;
  if (result.status !== 0) console.error(result.stdout,result.stderr);
  requireProcessSuccess(result,label);
  return result;
}
const rust = run('rust',root,'cargo',['test','--locked','--manifest-path','emitter/Cargo.toml',
  '--target-dir',target,'--lib','llbc_unit::aeneas_callbacks::checked_named_extraction',
  '--','--exact','--ignored'],{AENEAS_NAMED_INPUT:scoped,LLBC_REVISED_TODO_HOSTS:bindings,
    AENEAS_NAMED_PLAN:planFile});
assert.match(rust.stdout,/test result: ok\. 1 passed; 0 failed/);
const {edits,...schedule} = parseChecked(read(planFile));
assert.equal(schedule.sites.length,7);
assert.equal(new Set(schedule.sites.map(s=>s.target)).size,7);
const projected = project(original,edits);
const stale = structuredClone(edits);
stale[Object.keys(stale)[0]][0] = null;
assert.throws(()=>project(original,stale),/stale callback projection/);
const input = join(dir,'todo-dom.llbc');
write(input,projected);
function generate(label) {
  const out = join(dir,label);
  mkdirSync(out);
  const result = run(label,out,join(bundle,'aeneas'),['-backend','lean',input,'-dest',out,
    '-namespace','TodoMvcModel','-no-progress-bar']);
  assert.doesNotMatch(result.stdout+result.stderr,/generated the partial file|could not translate|ignoring the body/i);
  const raw = read(join(out,'Todo-dom.lean')).toString();
  assert.doesNotMatch(raw,/\bsorry(?:Ax)?\b|\badmit\b/);
  return raw;
}
const raw = generate('first');
assert.equal(generate('repeat'),raw);
const source = repair(raw,original);
const flags = ['-j1','-M8192','-DElab.async=false','-DwarningAsError=true'];
function compile(label, cwd, text) {
  write(join(cwd,'TodoDom.lean'),text);
  run(label,cwd,lean,[...flags,'-o','TodoDom.olean','TodoDom.lean']);
}
function check(label,cwd,bytes,negative=false) {
  const file = join(dir,label+'.json');
  write(file,bytes);
  const result = run(label,cwd,lean,[...flags,'--root='+join(root,'proof'),proof],{
    LEAN_PATH:[cwd,process.env.LEAN_PATH].filter(Boolean).join(delimiter),AENEAS_NAMED_SITES:file,
  },negative);
  if (negative) {
    const reason = requireKernelFalseClaim(result,label);
    assert.match(reason,/AeneasNamedCallbacks\.lean:/);
  } else {
    requireLeanSuccess(result,label,'ordered callback source, forwarders, targets and bytes checked');
  }
}
compile('compiled',dir,source);
const bytes = JSON.stringify(schedule);
check('sites',dir,bytes);
check('extra-byte',dir,bytes+'\n',true);
const swapped = structuredClone(schedule);
[swapped.sites[0].target,swapped.sites[1].target] = [swapped.sites[1].target,swapped.sites[0].target];
check('swapped',dir,JSON.stringify(swapped),true);
const staleApp = join(dir,'stale-app');
mkdirSync(staleApp);
const needle = 'listen app1 root';
assert.equal(source.split(needle).length,2);
compile('compiled-stale',staleApp,source.replace(needle,'listen app root'));
check('stale',staleApp,bytes,true);
const badCallee = join(dir,'bad-forwarder');
mkdirSync(badCallee);
const handler = 'finish_edit app event true';
assert.equal(source.split(handler).length,2);
compile('compiled-wrong-flag',badCallee,source.replace(handler,'finish_edit app event false'));
check('wrong-flag',badCallee,bytes,true);
assert.deepEqual([scoped,bindings,proof].map(stamp),baseline);
assert.equal(read(input).toString(),projected);
assert.equal(read(join(dir,'sites.json')).toString(),bytes);
const receipt = Object.fromEntries([input,planFile,join(dir,'sites.json'),join(dir,'TodoDom.lean'),
  join(dir,'TodoDom.olean')].map(p => [p.slice(dir.length+1),stamp(p)]));
write(join(dir,'receipt.json'),JSON.stringify({scoped:baseline[0],bindings:baseline[1],proof:baseline[2],
  artifacts:receipt},null,2)+'\n');
console.log('Revised Aeneas mount registration and seven callback targets checked. Four Lean mutations refused. JSON imports remain open.');
