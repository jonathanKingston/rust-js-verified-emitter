// Check Rust Result as data separately from the outer Aeneas evaluation.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {names,checkOptionResults} from './aeneas_option_result_checks.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {falseClaim,mutateProgramCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
import {absent,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success} from './cli_parity/checks.mjs';

const [bundle,bin,out]=process.argv.slice(2).map(s=>resolve(s));
assert.equal(process.argv.length,5);
mkdirSync(out);
const file=name=>join(out,name);
const source='tools/cli_equivalence/option_results.rs',mode='--option-results';
const rust={RUSTUP_TOOLCHAIN:read(join(root,'rust-toolchain.toml')).match(/channel = "([^"]+)"/)[1]};
const opts=['--edition=2024','-C','overflow-checks=on'];
const kernel=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true','--root='+out];
const env={LEAN_PATH:out+':'+process.env.LEAN_PATH};
const llbc=file('Options.llbc'),lean=file('Options.lean');
success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
  '--dest-file='+llbc,'--','--crate-type=lib','--out-dir='+out,...opts,source],rust),'Option result Charon');
success(run(join(bundle,'aeneas'),['-backend','lean',llbc,'-dest',out,'-namespace','Optional'],rust),'Option result Aeneas');
success(run('lean',[...kernel,'-o',file('Options.olean'),lean],env),'Option result source');
const width=save(file('Width.lean'),'def main : IO Unit := IO.println System.Platform.numBits\n');
const bits=Number(success(run('lean',[...kernel,'--run',width],env),'target width').trim());
const t=load(llbc).translated.target_information;
assert.equal(bits,64);
assert.equal(t.length,1);
assert.equal(t[0].value.target_pointer_size,8);
const header={version:1,module_name:'Options',target_key:t[0].key,pointer_bytes:8,lean_pointer_bits:bits,
  llbc_sha256:hash(llbc),llbc_bytes:Buffer.byteLength(read(llbc)),lean_sha256:hash(lean),lean_bytes:Buffer.byteLength(read(lean))};
const target=save(file('header.json'),header);
const roots=names.map(n=>'Optional.'+n);
const request=(key,flags)=>['Options',roots.join(','),file(key+'.json'),file(key+'.lean'),key+'.json',
  '--closed-calls','--source-target64',target,llbc,lean,...flags];
const requests=[request('Plain',[]),request('Artifact',[mode])];
const outcomes=file('outcomes.json');
success(run('lean',['-j1','-DwarningAsError=true','--run','proof/RunAeneasScalar.lean','--batch','Options',
  save(file('batch.json'),requests),outcomes],env),'Option result exports');
assert.deepEqual(load(outcomes),[
  {exit_code:1,error:'unsupported functional type: Aeneas.Std.core.result.Result Aeneas.Std.U32 Bool'},
  {exit_code:0,error:''},
]);
absent([file('Plain.json'),file('Plain.lean')]);
const cert=file('Artifact.lean'),doc=file('Artifact.json'),unit=load(doc).live_aeneas_option_result;
assert.deepEqual(unit.source_target,header);
assert.deepEqual(unit.functions.map(f=>f.name),roots);
const proof=p=>run('lean',[...kernel,p],env);
function checkProof(p,scope='whole'){
  const result=proof(p);
  if(result.status!==0)success(result,p);
  const log=requireClosedCompletion(result,read(p),p,names.length,scope);
  for(const [,axioms] of log.matchAll(/depends on axioms: \[([^\]]*)\]/g))
    assert(axioms.split(',').every(a=>['propext','Classical.choice','Quot.sound'].includes(a.trim())),p);
  save(p+'.log',log);
}
checkProof(cert);
const selection={roots,exports:names.map((name,i)=>({name,function:i})),boundary:'checked_rust_options',
  source_artifacts:{module_name:'Options',llbc:read(llbc),lean_module:read(lean)}};
const spec=save(file('aeneas.json'),selection);
const emit=(input,manifest,path,flags=[mode])=>run(join(bin,'scalar-unit-emit'),['aeneas',input,manifest,path,...flags],{PATH:''});
const js=file('aeneas.mjs'),again=file('repeat.mjs');
for(const dest of [js,again]){
  absent(pair(dest));
  success(emit(doc,spec,dest),'Aeneas checked Option to Result');
}
matchPair(js,again);
const bindings=save(file('bindings.json'),{owned_collections:true,export_only:names});
const legacy=file('legacy.mjs');
success(run(join(bin,'llbc-emit-js'),[llbc,legacy,bindings],{PATH:''}),'legacy Option to Result');
const contracts=new Contracts(out);
contracts.compare(await contracts.surface(legacy,names),await contracts.surface(js,names),
  Object.fromEntries(names.map(n=>[n,n])));
contracts.check();
const original=await moduleAt(legacy),api=await moduleAt(js);
const checks=checkOptionResults(original,api);
const native=file('native');
success(run('rustc',[...opts,'--cfg','native_oracle',source,'-o',native],rust),'native compile');
const rows=success(run(native,[]),'native').trim().split('\n').map(s=>JSON.parse(s));
assert.equal(rows.length,16);
save(file('native.json'),rows);
for(const impl of [original,api])for(const [x,b,...expected] of rows){
  assert.deepEqual([impl.wrap({value:x}),impl.wrap(null),impl.reject({value:b},x),impl.reject(null,x),
    impl.presence({value:x}),impl.presence(null)],expected);
}
const report={source:hash(source),revision:success(run('git',['rev-parse','HEAD']),'revision').trim(),
  inputs:{},native:rows.length*6,refused:['plain'],checks};
// Prove altered bytes with the same source signature before checking
// that only the original source theorem (then the stale bytes) fails.
const changed=mutateProgramCertificate(read(cert),0,'.boolean false','.boolean true','["boolean",false]','["boolean",true]');
const body=JSON.stringify(unit.functions[0].body);
const altered=replaceUnique(body,'["boolean",false]','["boolean",true]','Err payload');
mkdirSync(file('changed'));
const forged=save(file('changed/Artifact.json'),replaceUnique(read(doc),body,altered,'wrap body'));
checkProof(save(file('changed/Bytes.lean'),withoutSourceProofs(changed)),'callee-only');
for(const [tag,code,obligation] of [['Source',changed,'source_eq0'],['Stale',read(cert),'json_matches']]){
  const p=save(file('changed/'+tag+'.lean'),code),result=proof(p);
  save(p+'.log',(result.stdout??'')+(result.stderr??''));
  falseClaim(result,tag,p,obligation);
  report.refused.push(tag);
}

function reject(tag,reason,input,manifest=spec,flags){
  const dest=file(tag+'.mjs');
  absent(pair(dest));
  refusal(emit(input,manifest,dest,flags),tag,'scalar unit refused: '+reason,pair(dest));
  report.refused.push(tag);
}
function change(tag,reason,mutate){
  const u=structuredClone(unit),s=structuredClone(selection);
  mutate(u,s);
  assert.notDeepEqual([u,s],[unit,selection]);
  reject(tag,reason,save(file(tag+'.json'),JSON.stringify({live_aeneas_option_result:u})),save(file(tag+'-selection.json'),s));
}
const shape='expected a scalar Option match returning a Rust Result';
const mismatch='Aeneas Option match disagrees with the checked Rust projections';
const binding='Aeneas source artifact byte binding mismatch';
// Recompute the LLBC header too, so these cannot stop at the hash check.
function rebound(tag,reason,alter){
  change(tag,reason,(u,s)=>{
    const source=JSON.parse(s.source_artifacts.llbc);
    const item=source.translated.fun_decls.find(d=>d?.item_meta.name.at(-1).Ident?.[0]==='wrap');
    alter(item);
    const bytes=JSON.stringify(source);
    s.source_artifacts.llbc=bytes;
    u.source_target.llbc_bytes=Buffer.byteLength(bytes);
    u.source_target.llbc_sha256=createHash('sha256').update(bytes).digest('hex');
  });
}
rebound('hidden','expected a unique public monomorphic payload root',d=>d.item_meta.attr_info.public=false);
rebound('disagrees',mismatch,d=>{
  d.body=JSON.parse(replaceUnique(JSON.stringify(d.body),'"Bool":false','"Bool":true','bound Err value'));
});
change('wrong-export','invalid Option to Result export',(_,s)=>s.exports[1].function=0);
reject('ordinary','checked Option inputs require LLBC',doc,spec,[]);
reject('option-values','expected ordered scalar Option roots',doc,spec,['--option-values']);
reject('wrong-err',mismatch,forged);
reject('bare',shape,save(file('bare.json'),unit));
change('wrong-boundary','expected a checked Aeneas Option to Result root',(_,s)=>s.boundary='checked_rust_scalars');
change('unbound','pointer-aware Aeneas requires source_artifacts',(_,s)=>delete s.source_artifacts);
change('stale-lean',binding,(_,s)=>s.source_artifacts.lean_module+=' ');
change('stale-llbc',binding,(_,s)=>s.source_artifacts.llbc+=' ');
change('wrong-width','Aeneas pointer admission requires explicit matching 64-bit source and Lean widths',u=>u.source_target.lean_pointer_bits=32);
change('wrong-root',shape,(_,s)=>s.roots.reverse());
change('extra-body',shape,u=>u.functions.push(u.functions[0]));
change('wrong-arm-type',shape,u=>u.functions[0].body[2][1][1]='bool');
change('absent-binder',shape,u=>u.functions[0].body[2][1]=['result_ok','bool',['local',0]]);
change('wrong-local',shape,u=>u.functions[0].body[3][1][2][1]=1);
change('wrong-receiver',shape,u=>u.functions[1].body[1][1]=1);
change('wrong-parameter',shape,u=>u.functions[1].body[2][1][2][1]=0);
change('wrong-binder',mismatch,u=>u.functions[0].body[3][1][2]=['literal',0]);
change('wrong-result',mismatch,u=>u.functions[0].body[2][1]=['result_ok','bool',['literal',0]]);
change('too-large',shape,u=>u.functions[2].body[2][1][2][1]=2**32);
for(const key of ['Options.llbc','Options.lean','bindings.json','Artifact.lean','Artifact.json','native.json',
  'legacy.mjs','legacy.d.mts','aeneas.mjs','aeneas.d.mts'])report.inputs[key]=hash(file(key));
report.complete=true;
save(file('report.json'),report);
console.log('Checked Option matches returning Rust Result data',report.native,checks,report.refused.length);
