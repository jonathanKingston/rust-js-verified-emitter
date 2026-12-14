// Real LLBC and functional modules compiled independently from the same Rust.
import assert from 'node:assert/strict';
import {mkdirSync,writeFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,hash,load,matchPair,moduleAt,pair,read,root,run,save,success} from './cli_parity/checks.mjs';
import {requireKernelFalseClaim,requireLeanRejection} from './lean_rejection.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {mutateProgramCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
const [bundle,bin,out]=process.argv.slice(2).map(x=>resolve(x));
const emit=join(bin,'scalar-unit-emit'),cli=join(bin,'llbc-emit-js');
const args=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];
const mode='--live-vector-reads';
const driver=join(root,'proof/RunAeneasScalar.lean');
const opts=['--edition=2024','-C','overflow-checks=on'];
const rust={RUSTUP_TOOLCHAIN:read(join(root,'rust-toolchain.toml')).match(/channel = "([^"]+)"/)[1]};
const report={revision:success(run('git',['rev-parse','HEAD']),'revision').trim(),
  compiler:hash(emit),exporter:hash(join(root,'proof/ExportAeneasScalar.lean')),complete:false,commands:[],groups:{}};
mkdirSync(out);
const checkpoint=()=>writeFileSync(join(out,'report.json'),JSON.stringify(report,null,2)+'\n');
async function group(key,names,count) {
 const d=join(out,key);mkdirSync(d);
 const file=x=>join(d,x);
 const env={LEAN_PATH:d+':'+process.env.LEAN_PATH};
 const invoke=(tag,exe,argv,e={})=>{
  const r=run(exe,argv,e);
  for(const k of ['stdout','stderr'])save(file(tag+'.'+k),r[k]??'');
  if(r.error||r.signal)console.error(key,tag,r.status,r.signal,r.error);
  report.commands.push({key,tag,exe,argv,status:r.status,signal:r.signal,error:r.error?.message});
  checkpoint();
  return r;
 };
 const ok=(tag,exe,argv,e)=>success(invoke(tag,exe,argv,e),tag);
 const source=join(root,'tools/cli_equivalence/vector_'+key+'.rs');
 const input=file('IndexInput.llbc'),lean=file('IndexInput.lean'),header=file('target.json');
 const doc=file('unit.json'),cert=file('Artifact.lean'),manifest=file('manifest.json');
 const roots=names.map(x=>'Live.'+x),unit=load.bind(null,doc);
 const record=report.groups[key]={source:hash(source),roots,refusals:[]};
 ok('charon',join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast','--dest-file='+input,'--','--crate-type=lib','--out-dir='+d,...opts,source],rust);
 ok('extract',join(bundle,'aeneas'),['-backend','lean',input,'-dest',d,'-namespace','Live'],rust);
 const kernel=[...args,'--root='+d];
 ok('source','lean',[...kernel,'-o',file('IndexInput.olean'),lean],env);
 const width=save(file('Width.lean'),'def main : IO Unit := IO.println System.Platform.numBits\n');
 const bits=Number(ok('width','lean',[...kernel,'--run',width],env).trim());
 const translated=load(input).translated;
 assert.equal(bits,64);assert.equal(translated.target_information.length,1);
 const [target]=translated.target_information;assert.equal(target.value.target_pointer_size,8);
 const binding={version:1,module_name:'IndexInput',target_key:target.key,pointer_bytes:8,lean_pointer_bits:bits,
  llbc_sha256:hash(input),llbc_bytes:Buffer.byteLength(read(input)),lean_sha256:hash(lean),lean_bytes:Buffer.byteLength(read(lean))};
 save(header,binding);
 const targetArgs=['--source-target64',header,input,lean];
 const exportArgs=(list,json,proof,flags)=>['-j1','-DwarningAsError=true','--run',driver,'IndexInput',list.join(','),json,proof,'unit.json','--closed-calls',...flags];
 ok('export','lean',exportArgs(roots,doc,cert,[...targetArgs,mode]),env);
 const checked=(label,p,completion='whole')=>{
  const r=invoke(label,'lean',[...kernel,p],env);
  if (r.status!==0)success(r,label);
  requireClosedCompletion(r,read(p),label,count,completion);
  for(const [,axioms] of r.stdout.matchAll(/depends on axioms: \[([^\]]*)\]/g))
    assert(axioms.split(',').every(a=>['propext','Classical.choice','Quot.sound'].includes(a.trim())));
 };
 checked('proof',cert);
 const original=read(doc),body=unit().live_aeneas_index;
 assert.deepEqual(Object.keys(unit()),['live_aeneas_index']);
 assert.deepEqual(body.source_target,binding);
 assert.deepEqual(body.functions.map(x=>x.name),roots);
 const policy={roots,exports:names.map((name,i)=>({name,function:i})),boundary:'checked_rust_scalars',
   source_artifacts:{module_name:'IndexInput',llbc:read(input),lean_module:read(lean)}};
 save(manifest,policy);
 const config=save(file('bindings.json'),{owned_collections:true,export_only:names});
 for(const label of ['legacy','aeneas','repeat']){
  const js=file(label+'.mjs');
  absent(pair(js));
  if(label==='legacy')ok(label,cli,[input,js,config],{PATH:''});
  else ok(label,emit,['aeneas',doc,manifest,js,mode],{PATH:''});
  record[label]=pair(js).map(hash);
 }
 matchPair(file('aeneas.mjs'),file('repeat.mjs'));

 record.document=hash(doc);record.certificate=hash(cert);
 ok('native-build','rustc',[...opts,'--cfg','native_oracle',source,'-o',file('native')],rust);
 const rows=ok('native',file('native'),[]).trim().split('\n').map(JSON.parse);
 assert.equal(rows.length,key==='index'?36:48);save(file('rows.json'),rows);
 const api=await moduleAt(file('aeneas.mjs'));
 for(const row of rows) for(const [i,name] of names.entries()){
  const words=name==='flag'?row[1]:row[0],start=key==='index'?1:2;
  const expected=row[start+1+i],call=()=>api[name](words,row[start]);
  if(expected===null)assert.throws(call,{name:'Error',message:'Rust panic'});
  else assert.equal(call(),expected);
 }
 record.native=rows.length*names.length;
 const typings=save(file('compare.mts'),['legacy','aeneas'].map(x=>"import * as "+x+" from './"+x+".mjs';").join('\n')+
    '\nconst a:typeof legacy=aeneas,b:typeof aeneas=legacy;\n');
 ok('typescript',join(root,'node_modules/.bin/tsc'),['--noEmit','--strict','--module','NodeNext','--target','ES2022',typings]);
 await controls({key,file,doc,cert,original,policy,manifest,invoke,env,kernel,checked,record,exportArgs,roots,targetArgs});
 assert.equal(hash(doc),record.document);assert.equal(hash(cert),record.certificate);
 checkpoint();
 console.log(key,record.native,'native comparisons, live Aeneas proofs and repeat output');
}

function falseClaim(outcome,label,path,obligation) {
 const diagnostic=requireKernelFalseClaim(outcome,label);
 const errors=[...diagnostic.matchAll(/^(.+?\.lean):(\d+):\d+: error(?:\([^)]*\))?: /gm)];
 assert.equal(errors.length,1,label);
 const [,source,line]=errors[0];
 assert.equal(source,path);
 const preceding=read(path).split('\n').slice(0,Number(line)).join('\n');
 const claims=[...preceding.matchAll(/^theorem (\w+)\b/gm)];
 assert.equal(claims.at(-1)[1],obligation,label);
}
async function controls({key,file,doc,cert,original,policy,manifest,invoke,env,kernel,checked,record,exportArgs,roots,targetArgs}) {
 const invalid='expected a closed live vector read with a checked u32 selector';
 const reject=(name,input,spec=manifest,reason=invalid,flags=[mode])=>{
  const js=file(name+'.mjs');absent(pair(js));
  const r=invoke(name,emit,['aeneas',input,spec,js,...flags],{PATH:''});
  requireLeanRejection(r,name,'scalar unit refused: '+reason);
  assert.equal(r.stdout,'');
  if(reason===invalid)assert.equal(r.stderr.trim(),'scalar unit refused: '+invalid);
  absent(pair(js));record.refusals.push(name);
 };
 reject('ordinary',doc,manifest,'Aeneas scalar JSON:',[]);
 reject('private',save(file('private.json'),original.replace('live_aeneas_index','private_aeneas_result')));
 const malformed=(name,mutate,reason)=>{
  const value=JSON.parse(original);mutate(value.live_aeneas_index);
  assert.notDeepEqual(value,JSON.parse(original));
  reject(name,save(file(name+'.json'),JSON.stringify(value)),manifest,reason);
 };
 malformed('bad-width',u=>u.source_target.pointer_bytes=4,'Aeneas pointer admission requires explicit matching 64-bit');
 malformed('hidden',u=>u.functions.push({...u.functions[0],name:'Live.extra'}));
 malformed('misordered',u=>u.functions.reverse());
 malformed('result',u=>u.functions[0].result='bool');
 malformed('index-width',u=>u.functions[0].parameters[1]='usize');
 malformed('element',u=>u.functions[0].parameters[0].vector='bool');
 const sink=u=>key==='index'?u.functions[0].body:u.functions[0].body[3];
 malformed('wrong-receiver',u=>sink(u)[3][2][1]=1);
 malformed('wrong-index',u=>sink(u)[3][3][1]=23);
 malformed('narrow-cast',u=>sink(u)[2][1][1]='u32');
 malformed('different-index',u=>sink(u)[2][1][2]=['literal',4]);
 const manifestCases=[
  ['no-artifacts',m=>delete m.source_artifacts,'pointer-aware Aeneas requires source_artifacts'],
  ['wrong-module',m=>m.source_artifacts.module_name='Other','Aeneas source module identity mismatch'],
  ['stale-source',m=>m.source_artifacts.lean_module+=' ','Aeneas source artifact byte binding mismatch'],
  ['stale-llbc',m=>m.source_artifacts.llbc+=' ','Aeneas source artifact byte binding mismatch'],
  ['repeated-export',m=>m.exports[1].function=0],['unused-root',m=>m.exports.pop()],
  ['wrong-boundary',m=>m.boundary='checked_rust_text']
 ];
 for(const [tag,alter,reason='expected an unhosted word vector root'] of manifestCases){
  const changed=structuredClone(policy);alter(changed);
  reject(tag,doc,save(file(tag+'.json'),changed),reason);
 }
 if(key==='index'){
  const failed=[file('constant.json'),file('Constant.lean')];
  const requests=save(file('refused-requests.json'),[
    exportArgs(['Live.shared'],...failed,[...targetArgs,mode]).slice(4),
  ]);
  const outcomes=file('refused.json');
  const proc=invoke('refused-export','lean',['-j1','-DwarningAsError=true','--run',driver,'--batch','IndexInput',requests,outcomes],env);
  success(proc,'refused export batch');
  assert.equal(load(outcomes).length,1);
  const [outcome]=load(outcomes);
  assert.equal(outcome.exit_code,1);assert.equal(outcome.error,"unsupported scalar expression: Lean.Expr.app\n  (Lean.Expr.app\n    (Lean.Expr.const `Aeneas.Std.Usize.ofNat [])\n    (Lean.Expr.app\n      (Lean.Expr.app\n        (Lean.Expr.app (Lean.Expr.const `OfNat.ofNat [Lean.Level.zero]) (Lean.Expr.const `Nat []))\n        (Lean.Expr.lit (Lean.Literal.natVal 0)))\n      (Lean.Expr.app (Lean.Expr.const `instOfNatNat []) (Lean.Expr.lit (Lean.Literal.natVal 0)))))\n  (Lean.Expr.const `Live.shared._proof_1 [])");
  absent(failed);
  return;
 }
 malformed('wrapping',u=>u.functions[0].body[2][0]='wrapping_add');
 malformed('stale-selector',u=>sink(u)[2][1][2]=['param',1]);
 malformed('overflow',u=>u.functions[0].body[2][2][1]=2**32);
 malformed('negative',u=>u.functions[0].body[2][2][1]=-1);
 malformed('unexpected-call',u=>u.functions[0].body[2]=['call','Live.after',[]]);
 const proof=read(cert),from='["literal",1]',to='["literal",2]';
 const forged=mutateProgramCertificate(proof,0,'.literal ⟨1, by decide⟩','.literal ⟨2, by decide⟩',from,to);
 const bad=save(file('WrongOffset.lean'),forged);
 const coherent=save(file('BytesOnly.lean'),withoutSourceProofs(forged));
 writeFileSync(doc,replaceUnique(original,from,to,'checked offset'));
 try{
  checked('coherent-bytes',coherent,'callee-only');
  falseClaim(invoke('forged-source','lean',[...kernel,bad],env),'wrong checked offset',bad,'source_eq0');
  falseClaim(invoke('stale-bytes','lean',[...kernel,cert],env),'stale offset document',cert,'json_matches');
 }finally{writeFileSync(doc,original)}
 checked('restored',cert);
}
await group('offsets',['after','before','far','flag'],4);
await group('index',['lookup','at'],2);
report.complete=true;checkpoint();
