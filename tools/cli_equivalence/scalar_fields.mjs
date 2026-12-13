// Same Charon documents, independent reference executable, no hosted authority.
import assert from 'node:assert/strict';
import {requireLeanRejection} from '../lean_rejection.mjs';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';

const [bundle,work,build,out]=process.argv.slice(2).map(p=>resolve(p));
const old=join(work,'target-reference/debug/llbc-emit-js');
const app=join(build,'package/llbc-emit-js-standalone');
const strict=join(build,'package/llbc-emit-js-shared');
assert.equal(hash(app),load(join(build,'package/package.json')).standalone);
const file=name=>join(out,name);
mkdirSync(out);
copyFileSync(join(work,'inputs/scalar.mjs'),file('scalar.mjs'));
const contracts=new Contracts(out);
const source='tools/cli_equivalence/scalar_fields.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const rows=success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,20);
const report={source:hash(source),oracle:hash(old),candidate:hash(app),pairs:{},observations:0,stricter:0,refused:[],cuts:0,histories:0};
const names=['flip','toggle','inc','replace'];
function emit(binary,input,config,output) {
  absent(pair(output));
  const proc=run(binary,[input,output,config],{PATH:''});
  assert.equal(success(proc,output),'');
  assert.equal(proc.stderr,'');
  return artifacts(output);
}
function reject(id,input,config,reason,bin=app) {
  const output=file(id+'.mjs');
  absent(pair(output));
  refusal(run(bin,[input,output,config],{PATH:''}),id,'LLBC emission failed: '+reason,pair(output));
  report.refused.push(id);
}

const reviewed=join(build,'package/llbc-emit-js-reviewed');
assert.equal(hash(reviewed),load(join(build,'package/package.json')).reviewed);
const malformed={name:'TypeError',message:'Invalid Rust value'};
const badBool={name:'TypeError',message:'Expected a Rust bool'};
const withArg=name=>name==='toggle'||name==='replace';
function native(api,name) {
  for(const [tag,active,b,fx,fy,tx,result,ty,ix,iy,rx,ry] of rows) {
    const x={tag,active};
    assert.equal(api[name](x,b),name==='toggle'?result:undefined);
    const [n,flag]={flip:[fx,fy],toggle:[tx,ty],inc:[ix,iy],replace:[rx,ry]}[name];
    assert.deepEqual(x,{tag:n,active:flag});
  }
  for(const x of [null,[],{},Object.create({tag:1,active:true}),{tag:-1,active:true},{tag:1,active:1}])
    assert.throws(()=>api[name](x,true),malformed);
  if(withArg(name)){
    const x={tag:9,active:false};
    assert.throws(()=>api[name](x,1),badBool);
    assert.deepEqual(x,{tag:9,active:false});
  }
}

function observe(api,name,mode,cut=0) {
  const target={tag:0xffffffff,active:false},trace=[],fault={};
  const counts={tag:0,active:0};
  function mark(...args) {
    trace.push(args);
    if(trace.length===cut) throw fault;
  }
  const proxy=new Proxy(target,{
    getOwnPropertyDescriptor(x,k){mark('own',k);return Reflect.getOwnPropertyDescriptor(x,k);},
    get(x,k){
      mark('get',k);
      const n=++counts[k];
      if(mode==='moving' && k==='tag' && n===4) return 9;
      if(k==='active' && n===2) {
        if(mode==='invalid') return 1;
        if(mode==='moving') return !x[k];
      }
      return x[k];
    },
    set(x,k,v){
      mark('set',k,v);
      x[k]=mode==='setter' && k==='active'?!v:v;
      mark('committed',k,x[k]);
      return true;
    }
  });
  let result;
  try { result={value:api[name](proxy,mode==='bad'?1:true)}; }
  catch(e) {
    if(e===fault) result={interrupted:true};
    else {assert(e instanceof TypeError);result={name:e.name,message:e.message};}
  }
  if(cut) assert(result.interrupted);
  return {trace,result,target};
}
function compare(a,b,name) {
  native(a,name);native(b,name);
  report.observations+=rows.length;
  for(const mode of ['stable','moving','setter',...(withArg(name)?['bad']:[])]) {
    const expected=observe(a,name,mode);
    assert.deepEqual(observe(b,name,mode),expected);
    assert.deepEqual(expected.trace.slice(0,6),[
      ['own','tag'],['get','tag'],['get','tag'],['get','tag'],['own','active'],['get','active']]);
    if(mode==='setter'&&name==='toggle') assert.deepEqual(expected.result,{value:false});
    if(mode==='moving'&&name==='inc') assert.equal(expected.target.tag,10);
    if(mode==='stable'&&name==='inc') assert.equal(expected.target.tag,0);
    report.histories++;
    for(let cut=1;cut<=expected.trace.length;cut++){
      assert.deepEqual(observe(b,name,mode,cut),observe(a,name,mode,cut));
      report.cuts++;
    }
  }
  if(name==='toggle') {
    // Legacy returns the hostile getter result even though it is not a bool.
    const before=observe(a,name,'invalid'),after=observe(b,name,'invalid');
    assert.deepEqual(before.result,{value:1});
    assert.deepEqual(after.result,badBool);
    assert.deepEqual(after.trace,before.trace);
    assert.deepEqual(after.target,before.target);
    report.stricter++;
  }
}
const bad='expected a closed scalar field update';
const slot='invalid word update storage or value';
const operand='invalid word update operand or Copy evidence';
for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all',...names]) {
    const id=width+'-'+selection, selected=selection==='all'?names:[selection];
    const path=side=>file(id+'-'+side+'.mjs');
    const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
    const legacy=emit(old,input,config,path('old'));
    const shared=emit(app,input,config,path('shared'));
    emit(reviewed,input,config,path('reviewed'));
    matchPair(path('shared'),path('reviewed'));
    emit(app,input,config,path('again'));
    matchPair(path('shared'),path('again'));
    contracts.compare(await contracts.surface(path('old'),selected),await contracts.surface(path('shared'),selected),
      Object.fromEntries(selected.map(n=>[n,n])));
    const a=await moduleAt(path('old')),b=await moduleAt(path('shared'));
    for(const name of selected) compare(a,b,name);
    report.pairs[id]={input:digest,legacy,shared};
    if(selection!=='all') {
      const reason='storage plan refuses public or returned references';
      reject(id+'-strict',input,config,reason,strict);
      const bare=save(file(id+'-bare.json'),{export_only:selected});
      reject(id+'-bare',input,bare,reason);
    }
  }
  for(const [name,label,reason,change] of [

    ['flip','operator',operand,(_,s)=>{s[3].Assign[1].UnaryOp[0]='Neg';}],
    ['flip','copy',operand,(_,s)=>{s[2].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=99999;}],
    ['flip','type',slot,(_,s)=>{s[3].Assign[0].kind.Projection[1].Field[1]=0;}],
    ['flip','slot',slot,(_,s)=>{s[3].Assign[1].UnaryOp[1].Move.kind.Local=1;}],
    ['toggle','reuse',slot,(_,s)=>{s[5].Assign[1].Use[0].Copy[0]=s[2].Assign[0];}],
    ['toggle','arg-type',bad,d=>{d.body.Structured.locals.locals[2].ty={Untagged:{Scalar:{Integer:{Unsigned:'U32'}}}};}],
    ['toggle','wrong-read',slot,(_,s)=>{s[5].Assign[1].Use[0].Copy[0].kind.Projection[1].Field[1]=0;}],
    ['inc','wrong-target',operand,(d,s)=>{s[4].Call.call.func.Regular.kind.Fun=d.def_id;}],
    ['inc','unsafe',operand,(_,s)=>{s[4].Call.call.safety='Unsafe';}],
    ['inc','spill',slot,(_,s)=>{s[4].Call.on_unwind.statements[0].kind.StorageDead=3;}],
    ['inc','duplicate',bad,(d,s)=>{s[4].Call.on_unwind.statements[1].id=d.body.Structured.body.statements[2].id;}],
    ['inc','cleanup','scalar Core refuses call unwind effects',(_,s)=>{s[4].Call.on_unwind.statements[0].kind='Return';}],
    ['inc','local','invalid inherent integer method identity',(_,s,t)=>{
      t.fun_decls[s[4].Call.call.func.Regular.kind.Fun].item_meta.is_local=true;
    }],
  ]){
    const doc=load(input);
    const decl=doc.translated.fun_decls.find(f=>f?.item_meta.name.at(-1).Ident?.[0]===name);
    change(decl,decl.body.Structured.body.statements.map(s=>s.kind),doc.translated);
    const id=width+'-bad-'+label;
    reject(id,save(file(id+'.llbc'),doc),file(width+'-'+name+'.json'),reason);
  }
  assert.equal(hash(input),digest);
}
contracts.check();

const model=read(join(root,'proof/LiveScalarFields.lean'));
for(const [id,from,to,theorem] of [
  ['Stale','=> read next','=> let _ := next; read s','fresh_bool'],
  ['Wrap','fun n => n + 1','fun n => n + 0','wrapping_boundary']
]) {
  assert.equal(model.split(from).length,2);
  const path=save(file(id+'.lean'),model.replace(from,to));
  const proc=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,path]);
  const log=requireLeanRejection(proc,id);
  save(file(id+'.log'),log);
  const errors=[...log.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
  assert.equal(errors.length,1);
  const prefix=model.split('\n').slice(0,Number(errors[0][1])).join('\n');
  assert.equal([...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1],theorem);
  if(id==='Stale') {
    assert.equal(errors[0][2],'unsolved goals');
    assert(log.includes('⊢ read s = read next'));
  } else assert(errors[0][2].startsWith('Tactic `rfl` failed'));
}
assert.equal(Object.keys(report.pairs).length,10);
assert.equal(report.refused.length,42);
assert.equal(report.stricter,4);
save(file('report.json'),report);
console.log('Mixed field updates',report.observations,'native comparisons,',report.histories,
  'histories,',report.cuts,'exception prefixes and',report.refused.length,'refusals');
