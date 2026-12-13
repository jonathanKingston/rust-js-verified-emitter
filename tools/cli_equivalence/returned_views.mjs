// Compare immutable Rust string results with native Rust and the frozen driver.
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';
import {requireLeanRejection} from '../lean_rejection.mjs';

const [bundle,work,build,out]=process.argv.slice(2).map(p=>resolve(p));
const file=name=>join(out,name);
mkdirSync(out);
copyFileSync(join(work,'inputs/scalar.mjs'),file('scalar.mjs'));
const old=join(work,'target-reference/debug/llbc-emit-js');
const app=join(build,'package/llbc-emit-js-reviewed');
const direct=join(build,'package/llbc-emit-js-standalone');
const profile=load(join(build,'package/package.json'));
assert.equal(hash(app),profile.reviewed);
assert.equal(hash(direct),profile.standalone);
const contracts=new Contracts(out);
const source='tools/cli_equivalence/returned_views.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const decoder=new TextDecoder('utf8',{fatal:true,ignoreBOM:true});
const rows=success(run(file('native'),[]),'native').trim().split('\n').map(s=>
  JSON.parse(s).map(bytes=>decoder.decode(Uint8Array.from(bytes))));
assert.equal(rows.length,16);
const names=['pass','norm','change','insert','dollar'];
const report={source:hash(source),oracle:hash(old),reviewed:hash(app),direct:hash(direct),
  pairs:{},observations:0,invalid:0,refused:[]};
function check(before,after,name) {
  for(const row of rows) {
    assert.equal(row.length,names.length);
    const expected=row[names.indexOf(name)];
    assert.equal(before(row[0]),expected);
    assert.equal(after(row[0]),expected);
    report.observations++;
  }
  const hostile=new Proxy({},{get(){throw new Error('property read');}});
  for(const x of [null,undefined,0,false,[],{},hostile,new String('x'),'\ud800','\udc00','a\udc00x']) {
    for(const f of [before,after]) assert.throws(()=>f(x),{name:'TypeError',message:'Invalid Rust value'});
    report.invalid++;
  }
}
const view='expected an exact returned text view';
const replace='expected the original str replacement and literal loans';
const pattern='expected the standard str method and &str Pattern implementation';
const length='promoted string UTF-8 byte length metadata mismatch';
const copy=s=>s[1].Assign[1].Use[0].Copy;
const method=s=>s[9].Call.call.func.Regular;
const loan=s=>s[5].Assign[1].Ref;
const mutations=[
  ['pass','copy',view,(d,s)=>{copy(s)[0].kind.Local=0;}],
  ['pass','trait',view,(d,s)=>{copy(s)[1].Untagged.kind.TraitImpl.id=9999;}],
  ['pass','region',view,(d,s)=>{copy(s)[1].Untagged.kind.TraitImpl.generics.regions[0].Body=4;}],
  ['pass','variance',view,d=>{d.generics.regions[0].variance='Covariant';}],
  ['pass','escape',view,d=>{d.signature.output.Untagged.Ref[0].Var.Free=1;}],
  ['norm','owner',view,(d,s)=>{loan(s).place.kind.Projection[0].kind.Local=1;}],
  ['norm','metadata',view,(d,s)=>{loan(s).ptr_metadata.Read.kind.Projection[0].kind.Local=1;}],
  ['norm','borrow',view,(d,s)=>{loan(s).kind='Mut';}],
  ['norm','input',view,(d,s)=>{s[4].Call.call.args[0].Move.kind.Local=1;}],
  ['norm','reentry',view,(d,s)=>{s[4].Call.on_unwind.statements[1].kind='Return';}],
  ['norm','callee',view,(d,s)=>{s[4].Call.call.func.Regular.kind.Fun=d.def_id;}],
  ['change','order',replace,(d,s)=>{const a=s[9].Call.call.args;[a[1],a[2]]=[a[2],a[1]];}],
  ['change','cleanup',view,(d,s)=>{s[9].Call.on_unwind.statements[1].kind.StorageDead=3;}],
  ['change','pattern',pattern,(d,s,t)=>{t.fun_decls[method(s).kind.Fun].signature.is_unsafe=true;}],
  ['change','impl','expected the exact literal str pattern instantiation',(d,s)=>{
    method(s).generics.trait_refs[0].skip_binder.Untagged.kind.TraitImpl.id=9999;
  }],
  ['change','late',replace,(d,s)=>{method(s).generics.regions[1].Body=25;}],
  ['change','lifetime',replace,(d,s)=>{method(s).generics.types[0].Untagged.Ref[0].Body=12;}],
  ['insert','utf8',length,(d,s)=>{loan(s).ptr_metadata.Const.Untagged.kind.Integer.Unsigned[1]='2';}],
  ['dollar','global',length,(d,s,t)=>{t.global_decls[loan(s).place.kind.Global.id].value.Untagged.kind.Str='x';}],
  ['dollar','unknown','unknown promoted string global',(d,s)=>{loan(s).place.kind.Global.id=99999;}],
];
for(const width of ['host','wasm32']) {
  for(const isolated of [false,true]) {
    const label=width+(isolated?'-move':'');
    const input=file(label+'.llbc');
    success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
      '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
      ...(isolated?['--cfg','only_change']:[]),...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),label);
    const digest=hash(input);
    for(const selection of isolated?['change']:['all',...names]) {
      const id=label+'-'+selection,selected=selection==='all'?names:[selection],path=side=>file(id+'-'+side+'.mjs');
      const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
      for(const [side,binary] of [['old',old],['direct',direct],['reviewed',app],['again',app]]) {
        const output=path(side);
        absent(pair(output));
        const p=run(binary,[input,output,config],{PATH:''});
        assert.equal(success(p,output),'');
        assert.equal(p.stderr,'');
      }
      matchPair(path('reviewed'),path('again'));
      matchPair(path('reviewed'),path('direct'));
      contracts.compare(await contracts.surface(path('old'),selected),await contracts.surface(path('reviewed'),selected),
        Object.fromEntries(selected.map(n=>[n,n])));
      const a=await moduleAt(path('old')),b=await moduleAt(path('reviewed'));
      for(const name of selected) check(a[name],b[name],name);
      report.pairs[id]={input:digest,legacy:artifacts(path('old')),shared:artifacts(path('reviewed'))};
    }
    if(isolated) continue;
    for(const [name,tag,reason,edit] of mutations) {
      const doc=load(input),t=doc.translated;
      const d=t.fun_decls.find(f=>f?.item_meta.name.at(-1).Ident?.[0]===name);
      edit(d,d.body.Structured.body.statements.map(s=>s.kind),t);
      const id=width+'-bad-'+tag,output=file(id+'.mjs');
      absent(pair(output));
      const p=run(app,[save(file(id+'.llbc'),doc),output,file(width+'-'+name+'.json')],{PATH:''});
      refusal(p,id,'LLBC emission failed: '+reason,pair(output));
      report.refused.push(id);
    }
    assert.equal(hash(input),digest);
  }
}
contracts.check();
const proof=read(join(root,'proof/CoreOwnedText.lean'));
const from='op receiver.data pattern.data replacement.data';
assert.equal(proof.split(from).length,2);
const path=save(file('Swapped.lean'),proof.replace(from,'op receiver.data replacement.data pattern.data'));
const result=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,path]);
const log=requireLeanRejection(result,'swapped replacement and pattern');
save(file('Swapped.log'),log);
const errors=[...log.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
assert(errors[0][2].startsWith('Tactic `rfl` failed'));
assert(log.includes('⊢ asStr (invokeReplace op (borrow x) (borrow r) (borrow p)) = op x p r'));
assert.equal([...proof.split('\n').slice(0,Number(errors[0][1])).join('\n').matchAll(/^theorem (\w+)/gm)].at(-1)[1],'argument_order');
assert.equal(Object.keys(report.pairs).length,14);
assert.equal(report.refused.length,40);
save(file('report.json'),report);
console.log('Returned text',report.observations,'native comparisons,',report.invalid,'invalid calls,',
  report.refused.length,'refusals and swapped arguments rejected');
