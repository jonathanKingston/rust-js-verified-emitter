// Joint, unmodified mount + unmount extraction. Unlike the individual
// dependency probes, neither module nor callback bodies may be made opaque.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { delimiter, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseChecked, project, repair } from './aeneas_callback_projection.mjs';
import { specializePatterns, repairLiterals } from './aeneas_text_specialization.mjs';
import { normalizeLoops } from './aeneas_loop_exits.mjs';
import { requireKernelFalseClaim, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const root = fileURLToPath(new URL('..', import.meta.url));
const [stage,bundle,lean,target] = process.argv.slice(2).map(p=>resolve(p));
const out = join(stage,'functional-app');
mkdirSync(out);
const file = name => join(out,name);
const read = path => readFileSync(path);
const stamp = path => createHash('sha256').update(read(path)).digest('hex');
const write = (path,data) => writeFileSync(path,data,{flag:'wx'});
const scoped = join(stage,'revised-full-source','todo-dom.llbc');
const bindings = join(stage,'dom-bindings.json');
const inputs = [scoped,bindings].map(stamp);
const original = parseChecked(read(scoped));
const env = {...process.env, ELAN_TOOLCHAIN:read(join(root,'lean-toolchain')).toString().trim()};
delete env.ORDERED_REMOVAL_WITNESS;
delete env.AENEAS_NAMED_SITES;

function run(label, cwd, bin, args, extra={}, negative=false) {
  const result = spawnSync(bin,args,{cwd,encoding:'utf8',timeout:300_000,maxBuffer:8*1024*1024,
    env:{...env,...extra}});
  write(file(label+'.log'),String(result.stdout)+'\n'+String(result.stderr));
  if (negative) return result;
  if (result.status!==0) console.error(result.stdout,result.stderr);
  requireProcessSuccess(result,label);
  return result;
}
const rust = (label,name,extra)=>{
  const result = run(label,root,'cargo',['test','--locked','--manifest-path','emitter/Cargo.toml',
    '--target-dir',target,'--lib',name,'--','--exact','--ignored'],{
      LLBC_REVISED_TODO_HOSTS:bindings,AENEAS_NAMED_INPUT:scoped,...extra});
  assert.match(result.stdout,/test result: ok\. 1 passed; 0 failed/);
};
rust('named','llbc_unit::aeneas_callbacks::checked_named_extraction',{AENEAS_NAMED_PLAN:file('named.json')});
rust('patterns','scalar_core::owned_text::prefix::aeneas::exact_borrowed_patterns',
  {AENEAS_PATTERN_PLAN:file('patterns.json')});
const {edits,...sites} = parseChecked(read(file('named.json')));
write(file('sites.json'),JSON.stringify(sites));
const patterns = parseChecked(read(file('patterns.json')));
function normalize(authority) {
  const input = parseChecked(project(original,edits));
  const counts = specializePatterns(input.translated,authority);
  const expected = {prefix:17,split:2,replace:1,suffix:1};
  for (const [role,n] of Object.entries(expected)) assert.equal(counts[authority.roles[role]],n);
  assert.deepEqual(normalizeLoops(input.translated),{outer:1,returns:2,joins:1});
  return JSON.stringify(input);
}
const missing = structuredClone(patterns);
missing.sites.pop();
assert.throws(()=>normalize(missing),/unwitnessed pattern instance/);
const changed = structuredClone(patterns);
changed.sites[0].call.generics.regions[0].Body = 2**31;
assert.throws(()=>normalize(changed),/unwitnessed pattern instance/);
const projection = normalize(patterns);
assert.equal(normalize(patterns),projection);
const input = file('todo-dom.llbc');
write(input,projection);

function generate(label) {
  const dir = file(label);
  mkdirSync(dir);
  const result = run(label,dir,join(bundle,'aeneas'),['-backend','lean',input,
    '-namespace','TodoMvcModel','-dest',dir,'-no-progress-bar']);
  assert.doesNotMatch(result.stderr+result.stdout,/partial file|ignoring the body|could not translate/i);
  const raw = read(join(dir,'Todo-dom.lean')).toString();
  assert.doesNotMatch(raw,/\bsorry(?:Ax)?\b|\badmit\b|^axiom json\./m);
  for (const role of ['json.encode','json.decode','mount','unmount',...sites.sites.map(s=>s.name.at(-1))]) {
    assert.equal(raw.split('\ndef '+role+' ').length,2,'missing defined source '+role);
  }
  return raw;
}
const raw = generate('first');
assert.equal(generate('repeat'),raw);
const text = repairLiterals(repair(raw,original),original);
const flags = ['-j1','-M8192','-DElab.async=false','-DwarningAsError=true'];
function compile(label,dir,src) {
  write(join(dir,'TodoDom.lean'),src);
  run(label,dir,lean,[...flags,'-o','TodoDom.olean','TodoDom.lean']);
}
compile('compiled',out,text);
const artifacts = [input,file('TodoDom.lean'),file('TodoDom.olean'),file('sites.json')];
const baseline = artifacts.map(stamp);
const check = (label,module,dir=out,extra={},negative=false) => run(label,dir,lean,
  [...flags,'--root='+join(root,'proof'),join(root,'proof',module+'.lean')],
  {LEAN_PATH:[dir,env.LEAN_PATH].filter(Boolean).join(delimiter), ...extra},negative);
check('control','StructuredLoopExits');
requireLeanSuccess(check('storage','AeneasStorageWitness'),'storage','checked storage source, loop bodies and 34 escape pairs');
requireLeanSuccess(check('mount','AeneasNamedCallbacks',out,{AENEAS_NAMED_SITES:file('sites.json')}),
  'mount','ordered callback source, forwarders, targets and bytes checked');
const teardown = check('unmount','AeneasOrderedRemoval');
requireLeanSuccess(teardown,'unmount','ordered-removal {');
const line = /^ordered-removal (\{[^\n]*\})\n$/.exec(teardown.stdout);
assert(line);
write(file('schedule.json'),line[1]);
requireLeanSuccess(check('schedule','AeneasOrderedRemoval',out,{ORDERED_REMOVAL_WITNESS:file('schedule.json')}),
  'unmount byte check','ordered-removal bytes checked');
const forged = file('wrong-loop');
mkdirSync(forged);
const needle = 'ok (done (value1, next, true))';
assert.equal(text.split(needle).length,2);
compile('compile-mutant',forged,text.replace(needle,'ok (done (value1, next, false))'));
const refused = requireKernelFalseClaim(check('reject-mutant','AeneasStorageWitness',forged,{},true),'wrong loop exit');
assert.match(refused,/json\.decode_escapes_loop0_loop0\.body/);
assert.deepEqual([scoped,bindings].map(stamp),inputs);
assert.deepEqual(artifacts.map(stamp),baseline);
write(file('receipt.json'),JSON.stringify({original:inputs[0],bindings:inputs[1],projection:baseline[0],
  source:baseline[1],object:baseline[2],callbacks:baseline[3],teardown:stamp(file('schedule.json'))},null,2)+'\n');
console.log('Aeneas revised whole-source extraction passed both roots, seven callback targets, JSON source and loop controls.');
