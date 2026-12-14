import assert from 'node:assert/strict';
import {copyFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,hash,load,matchPair,moduleAt,pair,root,run,save,success} from './cli_parity/checks.mjs';
import {groups,selection} from './aeneas_live_vector_cases.mjs';
import {liveChecks} from './aeneas_live_index_checks.mjs';
import {updateChecks} from './aeneas_live_update_checks.mjs';

const [dir,pkg,reference,runtime]=process.argv.slice(2).map(x=>resolve(x));
const direct=join(pkg,'llbc-emit-js-standalone');
assert.equal(hash(direct),load(join(pkg,'package.json')).standalone);
const report=load(join(dir,'report.json'));
assert.equal(report.complete,true);
assert.equal(report.revision,success(run('git',['rev-parse','HEAD']),'revision').trim());
const checked={complete:false,reference:hash(reference),direct:hash(direct),runtime:hash(runtime),groups:{}};
for (const key of Object.keys(groups)){
  const {source,envelope,names,update}=selection(key);
  const file=x=>join(dir,key,x);
  const row=report.groups[key];
  assert.equal(hash(join(root,'tools/cli_equivalence',source)),row.source);
  assert.equal(hash(file('unit.json')),row.document);
  assert.equal(hash(file('Artifact.lean')),row.certificate);
  const doc=load(file('unit.json'))[envelope];
  assert.deepEqual(doc.functions.map(f=>f.name),names.map(name=>'Live.'+name));
  assert.equal(hash(file('IndexInput.llbc')),doc.source_target.llbc_sha256);
  assert.equal(hash(file('IndexInput.lean')),doc.source_target.lean_sha256);
  for (const label of ['legacy','aeneas','repeat'])
    assert.deepEqual(pair(file(label+'.mjs')).map(hash),row[label]);
  copyFileSync(runtime,file('scalar.mjs'));
  for(const [name,exe] of [['llbc',direct],['reference',reference]]) {
    const js=file(name+'.mjs');
    absent(pair(js));
    success(run(exe,[file('IndexInput.llbc'),js,file('bindings.json')],{PATH:''}),name);
    matchPair(js,file(name==='reference'?'legacy.mjs':'aeneas.mjs'));
  }
  const modules=await Promise.all(['reference','llbc','aeneas'].map(s=>moduleAt(file(s+'.mjs'))));
  const checks=(update?updateChecks:liveChecks)(key,...modules);
  checked.groups[key]={checks,pairs:Object.fromEntries(['reference','llbc','aeneas']
    .map(s=>[s,pair(file(s+'.mjs')).map(hash)]))};
  console.log('Live vectors',key,checks);
}
checked.complete=true;
save(join(dir,'comparison.json'),checked);
