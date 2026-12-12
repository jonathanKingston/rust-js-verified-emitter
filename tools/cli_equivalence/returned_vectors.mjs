// Positive programs outside the historical command inventory. All calls use
// the real unhosted package with only the ordinary collection setting.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,refusal,run,save,success}
  from '../cli_parity/checks.mjs';

const [bundle,work,build,dir] = process.argv.slice(2).map(p=>resolve(p));
const file = name=>join(dir,name);
const old = join(work,'target-reference/debug/llbc-emit-js');
const fresh = join(build,'package/llbc-emit-js-shared');
const source = 'tools/cli_equivalence/returned_vectors.rs';
assert.equal(hash(fresh),load(join(build,'package/package.json')).sha256);
mkdirSync(dir);
const options = ['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const oracle = success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
assert.equal(oracle.length,25);
function extract(name,...args) {
  const llbc = file(name+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default',
    '--no-dedup-serialized-ast','--dest-file='+llbc,'--','--crate-type=lib','--out-dir='+dir,
    ...options,...args,source]),name);
  return llbc;
}
const names = ['words','rows','ordered','pairs'];
const contracts = new Contracts(dir);
const report = {oracle:hash(old),candidate:hash(fresh),pairs:{},refused:[]};
function exercise(api) {
  for (const [a,b,words,rows,ordered,pairs] of oracle) {
    if (api.words) assert.deepEqual(api.words(a),words);
    if (api.rows) assert.deepEqual(api.rows(a),rows.map(id=>({id})));
    if (api.ordered) assert.deepEqual(api.ordered(a,b),ordered);
    if (api.pairs) assert.deepEqual(api.pairs(a,b),pairs.map(([left,right])=>({left,right})));
  }
  for (const fn of Object.values(api)) {
    assert.throws(()=>fn(-1,0),RangeError);
    assert.throws(()=>fn(2**32,1),RangeError);
  }
  if (api.pairs) {
    const saved=api.pairs(4,4);
    saved[0].left=7;
    saved.push(saved[0]);
    assert.equal(saved[1].left,4);
    assert.deepEqual(api.pairs(4,4),[{left:4,right:4},{left:4,right:4}]);
    assert(Object.is(api.pairs(-0,0)[0].left,-0));
  }
}
function emit(bin,args,js) {
  absent(pair(js));
  const result=run(bin,args,{PATH:''});
  assert.equal(success(result,js),'');
  assert.equal(result.stderr,'');
  return artifacts(js);
}
function reject(label,input,config,error) {
  const js=file(label+'.mjs');
  absent(pair(js));
  refusal(run(fresh,[input,js,config],{PATH:''}),label,'LLBC emission failed: '+error,pair(js));
  report.refused.push(label);
}
for (const width of ['host','wasm32']) {
  const input=extract(width,...(width==='host' ? [] : ['--target=wasm32-unknown-unknown']));
  const digest=hash(input);
  for(const selection of ['all',...names]) {
    const all=selection==='all', roots=all?names:[selection];
    const id=width+'-'+selection, path=side=>file(id+'-'+side+'.mjs');
    const config=save(file(id+'.json'),{owned_collections:true,...(all?{}:{export_only:roots})});
    const spec=save(file(id+'-unit.json'),{roots,exports:roots.map((name,i)=>({name,function:i})),
      boundary:'checked_rust_scalars'});
    const legacy=emit(old,[input,path('old'),config],path('old'));
    const shared=emit(fresh,[input,path('shared'),config],path('shared'));
    emit(fresh,[input,path('repeat'),config],path('repeat'));
    emit(join(build,'strict/scalar-unit-emit'),['llbc',input,spec,path('unit')],path('unit'));
    matchPair(path('shared'),path('unit'));
    matchPair(path('shared'),path('repeat'));
    contracts.compare(await contracts.surface(path('old'),roots),await contracts.surface(path('shared'),roots),
      Object.fromEntries(roots.map(n=>[n,n])));
    for (const side of ['old','shared']) exercise(await moduleAt(path(side)));
    report.pairs[id]={digest,legacy,shared};
  }
  const bad='expected a private fresh Vec with ordered scalar appends';
  const cleanup='fresh Vec needs its own exact release and resume';
  reject(width+'-no-collections',input,save(file(width+'-bare.json'),{export_only:['pairs']}),
    'unsupported shared public signature');
  for (const [label,reason,change] of [
    ['wrong-copy',bad,({copy})=>{copy[1].Untagged.kind.TraitImpl.id=999;}],
    ['owner-copy',bad,({copy})=>{copy[0].kind.Local=3;}],
    ['twice',bad,({aggregate})=>{aggregate[1][1]=aggregate[1][0];}],
    ['argument-order',bad,({s})=>{s.at(-2).StorageDead=2;}],
    ['new-unwind',cleanup,({s})=>{s[2].Call.on_unwind.statements[0].kind.StorageDead=1;}],
    ['drop-unwind',cleanup,({s})=>{s.at(-5).Drop.on_unwind.statements[0].kind.StorageDead=1;}],
    ['missing-release',cleanup,({s})=>{s[15].Call.on_unwind.statements.shift();}],
    ['final-move',bad,({s})=>{s.at(-6).Assign[1].Use[0].Move.kind.Local=2;}],
    ['wrong-cleanup',cleanup,({s})=>{s[30].Call.on_unwind.statements[1].kind.StorageDead=3;}],
    ['nominal',bad,({aggregate})=>{aggregate[0].Adt[0].id=6;}],
    ['stale-push',bad,({s})=>{s[30].Call.call.args[1]=s[15].Call.call.args[1];}],
  ]) {
    const doc=load(input);
    const decl=doc.translated.fun_decls.find(f=>f?.item_meta.name.at(-1).Ident?.[0]==='pairs');
    const s=decl.body.Structured.body.statements.map(step=>step.kind);
    assert.equal(s.length,40);
    const copy=s.find(k=>k.Assign?.[1].Use?.[0].Copy).Assign[1].Use[0].Copy;
    change({s,copy,aggregate:s[12].Assign[1].Aggregate});
    const id=width+'-'+label;
    reject(id,save(file(id+'.llbc'),doc),file(width+'-pairs.json'),reason);
  }
  assert.equal(hash(input),digest);
}
reject('user-drop',extract('drop','--cfg','custom_drop'),file('host-rows.json'),
  'fresh Vec requires a scalar row with no destructor');
assert.equal(Object.keys(report.pairs).length,10);
assert.equal(report.refused.length,25);
contracts.check();
save(file('report.json'),report);
console.log('Returned vectors',Object.keys(report.pairs).length,'pairs,',oracle.length,'native rows,',
  report.refused.length,'exact refusals');
