import assert from 'node:assert/strict';
import {copyFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,hash,load,matchPair,moduleAt,pair,root,run,save,success} from './cli_parity/checks.mjs';
import {groups,selection} from './aeneas_live_vector_cases.mjs';
import {wrappingChecks} from './aeneas_wrapping_store_checks.mjs';
import {reloadChecks} from './aeneas_store_reload_checks.mjs';
import {rowAppendChecks} from './aeneas_row_append_checks.mjs';
import {nestedChecks} from './aeneas_nested_vector_checks.mjs';
import {rowReadChecks} from './aeneas_row_read_checks.mjs';
import {arrayChecks} from './aeneas_fixed_array_checks.mjs';
import {removalChecks} from './aeneas_front_removal_checks.mjs';
import {realChecks} from './aeneas_real_vector_checks.mjs';
import {signedChecks} from './aeneas_signed_vector_checks.mjs';
import {optionalChecks} from './aeneas_optional_vector_checks.mjs';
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
  const {source,envelope,names,update,fixed,signed,optional,real,removal}=selection(key);
  const file=x=>join(dir,key,x);
  const row=report.groups[key];
  assert.equal(hash(join(root,'tools/cli_equivalence',source)),row.source);
  assert.equal(hash(file('unit.json')),row.document);
  assert.equal(hash(file('Artifact.lean')),row.certificate);
  const unit=load(file('unit.json')),doc=fixed||key==='wrappingStore'?unit:unit[envelope];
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
    if(name==='llbc'&&key==='wrappingStore'){
      // LLBC retains the scalar copies around the checked sibling. Pin
      // both full modules, require identical declarations and repeat LLBC.
      const expected={
        llbc: '6c0206adeeb24952a9a2bebe8e1caf41ce639ed799a83659c6e2b305ca22c538',
        aeneas: '6f5ed567b6ebb71bb6a244b3170c58ead6c62bf2f90efa74f3dbc0530e1968f8',
        types: 'e9eea2963d194f450d60296c2587e4c26bafc8e12c3d19e36aec75b4d785c130',
      };
      assert.equal(hash(js),expected.llbc);
      assert.equal(hash(file('aeneas.mjs')),expected.aeneas);
      assert.equal(hash(pair(js)[1]),expected.types);
      assert.equal(hash(pair(js)[1]),hash(file('aeneas.d.mts')));
      const repeat=file('repeat-llbc.mjs');
      absent(pair(repeat));
      success(run(exe,[file('IndexInput.llbc'),repeat,file('bindings.json')],{PATH:''}),'repeat LLBC');
      matchPair(js,repeat);
    }else if(fixed&&name==='llbc'){
      // Aeneas binds the cast separately. LLBC materializes the private
      // array before the cast. Pin both independently and compare the API.
      assert.equal(hash(js),'57502d5d451963524a9ac4006e11cc7703b53b5f0a0479256f401313ea55327d');
      assert.equal(hash(file('aeneas.mjs')),'9dbe4939796b0a9f35b0f04b683623ee47ca545f79ae69e13465b9a941e8be29');
      assert.equal(hash(pair(js)[1]),hash(file('aeneas.d.mts')));
    }else matchPair(js,file(name==='reference'?'legacy.mjs':'aeneas.mjs'));
  }
  const modules=await Promise.all(['reference','llbc','aeneas'].map(s=>moduleAt(file(s+'.mjs'))));
  const observe=removal?removalChecks:real?realChecks:optional?optionalChecks:signed?signedChecks:update?updateChecks:liveChecks;
  const checks=key==='wrappingStore'?wrappingChecks(...modules):
    key==='wordReload'||key==='boolReload'?reloadChecks(key,...modules):
    fixed?arrayChecks(...modules):key==='rowWrites'?rowAppendChecks(...modules):key==='nestedRows'?nestedChecks(...modules):key==='rows'?rowReadChecks(...modules):observe(key,...modules);
  checked.groups[key]={checks,pairs:Object.fromEntries(['reference','llbc','aeneas']
    .map(s=>[s,pair(file(s+'.mjs')).map(hash)]))};
  console.log('Indexed collections',key,checks);
}
checked.complete=true;
save(join(dir,'comparison.json'),checked);
