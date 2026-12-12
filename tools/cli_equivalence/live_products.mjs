// Live nominal products under the unhosted entry, with the legacy
// artifact produced separately from each unchanged Charon document.
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,refusal,run,save,success}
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
const source='tools/cli_equivalence/live_products.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const native=success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
assert.equal(native.length,20);
const report={source:hash(source),oracle:hash(old),candidate:hash(app),pairs:{},histories:0,cuts:0,refused:[]};
const names=['first','borrowed','sum','choose','nested','fresh','across'];
const pixel=(x,y)=>({x,y,extra:23});
const invalid={name:'TypeError',message:'Invalid Rust value'};
function check(api,name) {
  for(const [x,y,a,b,c,i,j,sum] of native) {
    const p=Object.freeze(pixel(x,y)),q=pixel(y,9);
    const args={first:[p],borrowed:[p],sum:[p],choose:[p,true],fresh:[p],nested:[{a:p,b:q}],across:[p,p]}[name];
    const expected={first:a,borrowed:a,choose:b,sum,nested:sum,across:sum,fresh:{x:i,y:j}}[name];
    if(expected===null) assert.throws(()=>api[name](...args),{name:'Error',message:'Rust panic'});
    else assert.deepEqual(api[name](...args),expected);
    if(name==='choose') assert.equal(api[name](p,false),c);
    if(name==='fresh') {
      const value=api[name](p);
      assert.notEqual(value,p);
      value.x=88;
      assert.deepEqual(api[name](p),expected);
    }
  }
  for(const wrong of [null,[],{},Object.create(pixel(3,4)),pixel(-1,0),pixel(0,2**32),pixel(true,1)])
    assert.throws(()=>api[name](wrong,true),invalid);
}
function history(api,name,mode,stop) {
  const trace=[],fault={};
  function observe(...site) {
    trace.push(site);
    if(trace.length===stop) throw fault;
  }
  let state=1;
  function watch(label,target) {
    return new Proxy(target,{
      getOwnPropertyDescriptor(t,k){observe(label,'own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
      get(t,k){observe(label,'read',k);return Reflect.get(t,k);},
      ownKeys(){assert.fail('ordinary records permit extra properties');},
      set(){assert.fail('unexpected write');}
    });
  }
  const a=watch('left',{get x(){return state++;},get y(){return state++;}});
  const b=watch('right',{get x(){state+=2;return state;},get y(){return state++;}});
  let reads=0;
  const group=watch('parent',{get a(){return ++reads%2===0?b:a;},b:a});
  const args=name==='nested'?[group]:name==='across'?[a,mode?a:b]:name==='choose'?[a,mode]:[a];
  let value;
  try {value=api[name](...args);}
  catch(e) {assert.equal(e,fault);value='injected';}
  if(stop) assert.equal(value,'injected');
  return {trace,state,value};
}
function emit(binary,input,config,output) {
  absent(pair(output));
  const proc=run(binary,[input,output,config],{PATH:''});
  assert.equal(success(proc,output),''); assert.equal(proc.stderr,'');
  return artifacts(output);
}
function reject(id,input,config,reason,bin=app,flags=[]) {
  const output=file(id+'.mjs');
  absent(pair(output));
  refusal(run(bin,[input,output,config,...flags],{PATH:''}),id,'LLBC emission failed: '+reason,pair(output));
  report.refused.push(id);
}
for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all',...names]) {
    const id=width+'-'+selection;
    const selected=selection==='all'?names:[selection], path=side=>file(id+'-'+side+'.mjs');
    const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
    const legacy=emit(old,input,config,path('old'));
    const shared=emit(app,input,config,path('shared'));
    emit(app,input,config,path('again'));
    matchPair(path('shared'),path('again'));
    contracts.compare(await contracts.surface(path('old'),selected),await contracts.surface(path('shared'),selected),
      Object.fromEntries(selected.map(n=>[n,n])));
    const a=await moduleAt(path('old')),b=await moduleAt(path('shared'));
    for(const name of selected) {
      check(a,name);check(b,name);
      for(const mode of name==='choose'||name==='across'?[false,true]:[false]){
        const expected=history(a,name,mode);
        assert.deepEqual(history(b,name,mode),expected);
        report.histories++;
        for(let cut=1;cut<=expected.trace.length;cut++) {
          assert.deepEqual(history(b,name,mode,cut),history(a,name,mode,cut));
          report.cuts++;
        }
      }
    }
    report.pairs[id]={input:digest,legacy,shared};
  }
  const config=file(width+'-first.json');
  const before=await moduleAt(file(width+'-first-old.mjs')),after=await moduleAt(file(width+'-first-shared.mjs'));
  const late=()=>{let reads=0;return {get x(){return ++reads===4?-1:8;},y:2};};
  assert.equal(before.first(late()),-1);
  assert.throws(()=>after.first(late()),invalid);
  reject(width+'-ordinary',input,config,'unsupported shared public signature',strict);
  for(const flag of ['live','owned']) reject(width+'-'+flag,input,config,
    'public payload parameters require scalars or owned tagged values',strict,['--'+flag+'-payloads']);
  const changed=(label,apply)=>{
    const doc=load(input);
    const decl=doc.translated.fun_decls.find(f=>f?.item_meta.name.at(-1).Ident?.[0]==='first');
    const slot=decl.body.Structured.body.statements[1].kind.Assign;
    apply(slot,decl,doc);
    return save(file(width+'-'+label+'.llbc'),doc);
  };
  const index=(slot,k)=>{slot[1].Use[0].Copy[0].kind.Projection[1].Field[1]=k;};
  const different=changed('second',slot=>index(slot,1));
  for(const [side,binary] of [['old',old],['shared',app]]) {
    const output=file(width+'-second-'+side+'.mjs');
    emit(binary,different,config,output);
    assert.equal((await moduleAt(output)).first(pixel(3,9)),9);
  }
  reject(width+'-field',changed('unknown-field',slot=>index(slot,3)),config,'payload function 20: unknown payload field');
  reject(width+'-copy',changed('bad-copy',slot=>{slot[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=999;}),config,'payload function 20: payload Copy witness mismatch');
  const bodyScope='live product requires one scoped readonly receiver';
  for(const [label,reason,change] of [
    ['free','invalid payload parameter region',f=>{f.signature.inputs[0].Untagged.Ref[0].Var.Free=1;}],
    ['bound','payload requires safe monomorphic Rust value calls',f=>{f.generics.regions[0].late_bound=false;}],
    ['alias',bodyScope,(f,b)=>{b.locals.locals[1].ty.Untagged.Ref[2]='Mut';}],
    ['region',bodyScope,(f,b)=>{b.locals.locals[1].ty.Untagged.Ref[0].Body=0;}],
    ['extent',bodyScope,(f,b)=>{b.bound_body_regions=3;}],
    ['nominal',bodyScope,(f,b)=>{b.locals.locals[1].ty.Untagged.Ref[1].Untagged.Adt.id=999;}],
  ]) {
    const doc=load(input);
    const decl=doc.translated.fun_decls.find(f=>f?.item_meta.name.at(-1).Ident?.[0]==='borrowed');
    change(decl,decl.body.Structured);
    reject(width+'-'+label,save(file(width+'-'+label+'.llbc'),doc),file(width+'-borrowed.json'),reason);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,16);
assert.equal(report.refused.length,22);
save(file('report.json'),report);
console.log('Live products',report.histories,'ordered histories,',report.cuts,'exception cuts,',
  report.refused.length,'exact refusals and',native.length,'native rows');
