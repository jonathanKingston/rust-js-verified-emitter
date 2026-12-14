import {checkSignedStore, checkUpdates} from './aeneas_record_update_checks.mjs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {requireAeneasExporterRejection} from './lean_rejection.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {falseClaim,mutateProgramCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
import {absent,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success} from './cli_parity/checks.mjs';

const [bundle,bin,out]=process.argv.slice(2,5).map(s=>resolve(s));
const signed=process.argv[5]==='--signed-stores';
assert.equal(process.argv.length,signed?6:5);
mkdirSync(out);
const file=name=>join(out,name);
const source=signed?'tools/aeneas_signed_store_fixture.rs':'tools/aeneas_record_updates_fixture.rs', nested='tools/cli_equivalence/nested_fields.rs';
const rust={RUSTUP_TOOLCHAIN:read(join(root,'rust-toolchain.toml')).match(/channel = "([^"]+)"/)[1]};
const kernel=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true','--root='+out];
const env={LEAN_PATH:out+':'+process.env.LEAN_PATH};
const opts=['--edition=2024','-C','overflow-checks=on'];
const llbc=file('Updates.llbc'),lean=file('Updates.lean');
const doc=file('unit.json'),cert=file('Artifact.lean');
const names=signed?['set']:['write','deep','update','reverse'],roots=names.map(n=>'Mutable.'+n);
const mode='--live-record-updates';
success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
  '--dest-file='+llbc,'--','--crate-type=lib','--out-dir='+out,...opts,source],rust),'record update Charon');
success(run(join(bundle,'aeneas'),['-backend','lean',llbc,'-dest',out,'-namespace','Mutable'],rust),'record update Aeneas');
success(run('lean',[...kernel,'-o',file('Updates.olean'),lean],env),'record update module');
const width=save(file('Width.lean'),'def main : IO Unit := IO.println System.Platform.numBits\n');
const bits=Number(success(run('lean',[...kernel,'--run',width],env),'target width').trim());
const t=load(llbc).translated.target_information;
assert.equal(bits,64);assert.equal(t.length,1);assert.equal(t[0].value.target_pointer_size,8);
const header={version:1,module_name:'Updates',target_key:t[0].key,pointer_bytes:8,lean_pointer_bits:bits,
  llbc_sha256:hash(llbc),llbc_bytes:Buffer.byteLength(read(llbc)),lean_sha256:hash(lean),lean_bytes:Buffer.byteLength(read(lean))};
success(run('lean',['-j1','-DwarningAsError=true','--run','proof/RunAeneasScalar.lean','Updates',roots.join(','),
  doc,cert,'unit.json','--closed-calls','--source-target64',save(file('header.json'),header),llbc,lean,...(signed?['--signed-stores']:[])],env),'record export');
const unit=load(doc),code=read(cert);
assert.deepEqual(unit.source_target,header);
assert.deepEqual(unit.functions.map(f=>f.name),roots);
const proof=(path,label,count=names.length,portion='whole')=>{
  const checked=run('lean',[...kernel,path],env);
  if(checked.status!==0)success(checked,label);
  const ledger=requireClosedCompletion(checked,read(path),label,count,portion);
  for(const [,axioms] of ledger.matchAll(/depends on axioms: \[([^\]]*)\]/g))
    assert(axioms.split(',').every(a=>['propext','Classical.choice','Quot.sound'].includes(a.trim())),label);
  save(path+'.log',ledger);
};
proof(cert,'mutable source and bytes');
const spec={roots,exports:names.map((name,functionId)=>({name,function:functionId})),boundary:'checked_rust_scalars',
  source_artifacts:{module_name:'Updates',llbc:read(llbc),lean_module:read(lean)}};
const manifest=save(file('selection.json'),spec);
const config=save(file('bindings.json'),{owned_collections:true,export_only:names});
const js=file('aeneas.mjs'),legacy=file('legacy.mjs');
const emit=(document,selection,path,flags=[mode])=>run(join(bin,'scalar-unit-emit'),['aeneas',document,selection,path,...flags],{PATH:''});
success(run(join(bin,'llbc-emit-js'),[llbc,legacy,config],{PATH:''}),'record legacy');
for(const target of [js,file('repeat.mjs')]){
  absent(pair(target));success(emit(doc,manifest,target),'record update emission');
}
matchPair(js,file('repeat.mjs'));

// Changing only the projected field is type correct. Regenerate coherent
// body witnesses so that the source claim, then only the stale bytes, fail.
const mutated=file('changed');
mkdirSync(mutated);
const idx=signed?0:2,id=unit.functions[idx].result.record;
const old=signed?'["param",1]':'["field",'+id+',1,["param",0]]',bad='["field",'+id+',0,["param",0]]';
const altered=mutateProgramCertificate(code,idx,signed?'.param 1':'.field '+id+' 1 (.param 0)','.field '+id+' 0 (.param 0)',old,bad);
save(join(mutated,'unit.json'),replaceUnique(read(doc),old,bad,'projected value'));
proof(save(join(mutated,'Bytes.lean'),withoutSourceProofs(altered)),'coherent update bytes',names.length,'callee-only');
for(const [name,claim,obligation] of [['Source',altered,'source_eq'+idx],['Stale',code,'json_matches']]){
  const path=save(join(mutated,name+'.lean'),claim);
  const result=run('lean',[...kernel,path],env);
  save(path+'.log',(result.stdout??'')+(result.stderr??''));
  falseClaim(result,'update '+name,path,obligation);
}
const report={revision:success(run('git',['rev-parse','HEAD']),'revision').trim(),
  source:hash(source),...(signed?{}:{nested:hash(nested)}),inputs:{},refused:[]};
const wrongBody='expected one nested word update or a sibling copy and replacement';
const wrongRoot='expected a unique mutable product in the selected extraction namespace';
const wrongSchema='functional product does not match the original Rust record';
const binding='Aeneas source artifact byte binding mismatch';
const digest=s=>createHash('sha256').update(s).digest('hex');
function reject(tag,reason,change,flags) {
  const [u,s]=[structuredClone(unit),structuredClone(spec)];
  change(u,s);
  if(!flags)assert.notDeepEqual([u,s],[unit,spec]);
  const path=file(tag+'.mjs');
  absent(pair(path));
  const result=emit(save(file(tag+'.json'),u),save(file(tag+'-spec.json'),s),path,flags);
  refusal(result,tag,'scalar unit refused: '+reason,pair(path));
  report.refused.push(tag);
}
if(!signed)reject('ordinary','unused Aeneas source_target/source_artifacts',()=>{},[]);
reject('missing-source','pointer-aware Aeneas requires source_artifacts',(_,s)=>delete s.source_artifacts);
reject('changed-module',binding,(_,s)=>s.source_artifacts.lean_module+=' ');
reject('changed-llbc',binding,(_,s)=>s.source_artifacts.llbc+=' ');
reject('bad-width','Aeneas pointer admission requires explicit matching 64-bit source and Lean widths',u=>u.source_target.lean_pointer_bits=32);
function forged(tag,message,change) {
  reject(tag,message,(u,s)=>{
    const src=JSON.parse(s.source_artifacts.llbc);
    const select=name=>src.translated.fun_decls.find(d=>d?.item_meta.name.at(-1).Ident?.[0]===name);
    change(select);
    const bytes=JSON.stringify(src);
    s.source_artifacts.llbc=bytes;
    u.source_target.llbc_bytes=Buffer.byteLength(bytes);
    u.source_target.llbc_sha256=digest(bytes);
  });
}
if(signed){
  const scalar='expected a closed scalar field update';
  // The owned Rust function returns exactly the same pure value as the
  // borrowed function. Prove it independently, then refuse a live setter.
  const exportOther=name=>run('lean',['-j1','-DwarningAsError=true','--run',
    'proof/RunAeneasScalar.lean','Updates','Mutable.'+name,file(name+'-unit.json'),
    file(name+'.lean'),name+'-unit.json','--closed-calls','--source-target64',
    file('header.json'),llbc,lean,'--signed-stores'],env);
  success(exportOther('owned'),'signed owned source');
  proof(file('owned.lean'),'signed owned source and bytes');
  const owned=load(file('owned-unit.json'));
  assert.deepEqual(owned,{...unit,functions:[{...unit.functions[0],name:'Mutable.owned'}]});
  const ignored=exportOther('ignore');
  requireAeneasExporterRejection(ignored,'ignored parameter',{kind:'signed-store'});
  absent([file('ignore-unit.json'),file('ignore.lean')]);
  save(file('ignore.stderr'),ignored.stderr);
  report.refused.push('ignored-parameter');
  reject('ordinary','Aeneas scalar JSON: data did not match any variant of untagged enum Scalar at line 21 column 9',()=>{},[]);
  reject('changed-type',wrongBody,u=>u.functions[0].parameters[1]='u32');
  reject('unsigned-field',wrongBody,u=>u.records[id].fields[0].ty='u32');
  reject('extra-read',wrongBody,u=>u.functions[0].body[1][2][0]=['field',id,0,['param',0]]);
  reject('wrong-field',wrongSchema,u=>u.records[id].fields[0].name='y');
  reject('other-layout',wrongSchema,u=>u.records[id].name='Mutable.Other');
  reject('owned','dispatch prefix requires an exact closed product nominal',(u,s)=>{
    Object.assign(u,owned);
    s.roots[0]='Mutable.owned';
  });
  forged('shared-place',scalar,get=>get('set').signature.inputs[0].Untagged.Ref[2]='Shared');
  forged('wrong-binder',scalar,get=>get('set').generics.regions[0].late_bound=false);
  forged('duplicate-name',wrongRoot,get=>get('ignore').item_meta.name=get('set').item_meta.name);
  forged('extern','standalone updates require an unhosted source',get=>get('set').item_meta.is_extern=true);
}else{
  reject('repeated','expected one scalar-boundary export per mutable product root',(_,s)=>s.exports[1].function=0);
  reject('wrong-boundary','expected one scalar-boundary export per mutable product root',(_,s)=>s.boundary='checked_rust_text');
  reject('mixed-namespace',wrongRoot,(u,s)=>u.functions[1].name=s.roots[1]='Other.deep');
  reject('missing-root',wrongRoot,u=>u.functions.pop());
  reject('bad-field',wrongSchema,u=>u.records[id].fields[0].name='renamed');
  reject('bad-nominal',wrongSchema,u=>u.records[id].name='Mutable.Other');
  reject('wrong-child',wrongBody,u=>u.functions[0].body[1][2][0][1]=id);
  reject('extra-write',wrongBody,u=>u.functions[1].body[1][2][0]=['param',1]);
  reject('stale-field',wrongBody,u=>u.functions[2].body[1][2][0][2]=0);
  reject('old-snapshot',wrongBody,u=>u.functions[2].body[1]=['param',0]);
  reject('opposite-write','sibling update disagrees with the Rust write order',u=>u.functions[2].body=u.functions[3].body);
  const place='expected a checked nested u32 store';
  forged('wrong-binder',place,get=>get('write').generics.regions[0].late_bound=false);
  forged('shared-place',place,get=>get('write').signature.inputs[0].Untagged.Ref[2]='Shared');
  forged('wrong-slot',place,get=>get('deep').body.Structured.body.statements[3].kind.Assign[1].Use[0].Move.kind.Local=2);
  forged('modified-leaf','invalid nested store projection',get=>get('write').body.Structured.body.statements[3].kind.Assign[0].kind.Projection[1].Field[1]=1);
  forged('reordered-place','sibling update disagrees with the Rust write order',get=>get('update').body=get('reverse').body);
  forged('duplicate-name',wrongRoot,get=>get('update').item_meta.name=get('reverse').item_meta.name);
  forged('extern','standalone updates require an unhosted source',get=>get('deep').item_meta.is_extern=true);
}
const oldApi=await moduleAt(legacy),api=await moduleAt(js);
for(const flag of signed?['signed_oracle']:['native_oracle','sibling_oracle']){
  const native=file(flag);
  success(run('rustc',[...opts,'--cfg',flag,source,'-o',native],rust),flag+' compile');
  const rows=success(run(native,[]),flag).trim().split('\n').map(s=>JSON.parse(s));
  assert.equal(rows.length,64);
  for(const mod of [oldApi,api]){
    if(flag==='signed_oracle')for(const [x,k,expected] of rows){
      const value={x};
      assert.equal(mod.set(value,k),undefined);
      assert.equal(value.x,expected);
    }else if(flag==='native_oracle')for(const [x,y,a,b,rank] of rows){
      const before={x},after={x},view={at:after},window={rank:3,content:view};
      assert.equal(mod.write({at:before},y),undefined);
      assert.equal(mod.deep(window,y),undefined);
      assert.equal(window.content,view);assert.equal(view.at,after);
      assert.deepEqual([before.x,after.x,window.rank],[a,b,rank]);
    }else for(const [x,y,k,a,b,c,d] of rows){
      const left={x,y},right={x,y};
      assert.equal(mod.update(left,k),undefined);assert.equal(mod.reverse(right,k),undefined);
      assert.deepEqual([left.x,left.y,right.x,right.y],[a,b,c,d]);
    }
  }
  save(file(flag+'.json'),rows);
  report[flag]=rows.length*(signed?1:2);
}
const contracts=new Contracts(out);
contracts.compare(await contracts.surface(legacy,names),await contracts.surface(js,names),Object.fromEntries(names.map(n=>[n,n])));
contracts.check();
report.checks=(signed?checkSignedStore:checkUpdates)(oldApi,api);
for(const path of ['Updates.llbc','Updates.lean','bindings.json','unit.json','Artifact.lean','legacy.mjs','legacy.d.mts','aeneas.mjs','aeneas.d.mts'])
  report.inputs[path]=hash(file(path));
report.complete=true;
save(file('report.json'),report);
console.log('Aeneas live record updates with source and byte controls and strict TS',names,report.refused.length,report.checks);
