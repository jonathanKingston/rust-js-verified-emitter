// Execute the exact reviewed and production pairs retained by the inventory.
// Keep these commands fixed even when more combinations become admissible.
import assert from 'node:assert/strict';
import {copyFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {artifacts,Contracts,load,moduleAt,read,save} from '../../cli_parity/checks.mjs';

const [dir,scalar]=process.argv.slice(2).map(x=>resolve(x));
const fixture=read(join(import.meta.dirname,'../inventory/modules.jsonl')).trim().split('\n').map(x=>JSON.parse(x));
const report=load(join(dir,'report.json'));
const types=new Contracts(dir);
const extra=['all_words','mix_text_norm_words_bit','mix_complex_flag_words_at'];
const included=probes();
const selected=fixture.filter(x=>(x.name.startsWith('with_') && Object.hasOwn(included,x.cases[1][1])) || extra.includes(x.name));
assert.equal(selected.length,23);
function probes() {
  const row={tag:22,active:true};
  const max=0xffffffff;
  const text=[[' old 🙂old  '],[''],['é\u2003']];
  return {
    lookup:[[[0,max],1],[[1],max]], at:[[[0,2],1],[[],0]], shared:[[[max]],[[]]],
    drop_item:[[[5,7]],[[]]],transfer:[[[1,2]],[[]]],put:[[[false],true],[[],false]],
    bit:[[[false]],[[]]],nested:[[[[4]]],[[[]]],[[]]],take:[[[4,9]],[[]]],
    pass:text,keep:text,is_empty:text,change:text,norm:text,
    opt:[[null],[{value:row}]],build:[[0,false],[max,true]],tags:[[[row]],[[]]],
    add:[[[],max],[[row],4]],flag:[[{ok:4},1],[{err:false},max],[{ok:max},1]],
    check:[[{ok:undefined}],[{err:max}]],
  };
}
const calls={...included,plus:[[0],[0xfffffffe],[0xffffffff]],source:[[0,1],[2,0xffffffff]]};
function observe(fn,values) {
  const args=structuredClone(values);
  let result;
  try {
    result=fn(...args);
  } catch(e) {
    assert(e instanceof Error);
    return {args,failure:[e.name,e.message]};
  }
  return {args,result,alias:args.findIndex(v=>typeof v==='object'&&v!==null&&Object.is(v,result))};
}
let comparisons=0;
for(const {name,rust} of selected) {
  const root=join(dir,'modules-'+name);
  const names=[...rust.matchAll(/^pub fn (\w+)\(/gm)].map(m=>m[1]);
  const row=report.cases['modules/'+name+'/all'];
  copyFileSync(scalar,join(root,'scalar.mjs'));
  const apis=[],surfaces=[];
  for(const [label,expected] of [['oracle',row.reference],['candidate',row.candidate]]) {
    const file=join(root,'all-'+label+'.mjs');
    assert.deepEqual(artifacts(file).map(x=>x.sha256),[expected.js,expected.ts]);
    surfaces.push(await types.surface(file,names));
    apis.push(await moduleAt(file));
  }
  types.compare(...surfaces,Object.fromEntries(names.map(n=>[n,n])));
  for(const n of names) for(const args of calls[n]) {
    const before=observe(apis[0][n],args);
    if(before.failure) assert.deepEqual(before.failure,['Error','Rust panic']);
    assert.deepEqual(observe(apis[1][n],args),before,name+' '+n);
    comparisons++;
  }
}
types.check();
save(join(dir,'combined.json'),{modules:selected.map(x=>x.name),comparisons});
console.log('Combined module replay',selected.length,'modules',comparisons,'calls');
