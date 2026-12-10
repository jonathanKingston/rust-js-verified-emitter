// Fresh LLBC source→Core→Oxc observations, independently controlled by native Rust.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
const c=JSON.parse(readFileSync(process.argv[2],'utf8'));
const snapshot=await import(pathToFileURL(c.snapshot));
const rewrite=await import(pathToFileURL(c.rewrite));
const legacy=await import(pathToFileURL(c.legacy));
const cases=[];for(const n of [0,1,7,9,0x7fffffff,0x80000000,0xfffffffe,0xffffffff])for(const b of [false,true])cases.push([n,b]);
function run(command,args,input){const r=spawnSync(command,args,{input,encoding:'utf8'});assert.equal(r.status,0,r.stderr);return r.stdout.trim().split('\n')}
function expected(row){if(row==='panic')return 'panic';const p=row.split(' ');assert.equal(p.length,7);const flag=i=>{assert(['true','false'].includes(p[i]));return p[i]==='true'};return {before:{count:Number(p[0]),enabled:flag(4)},after:{count:Number(p[1]),enabled:flag(5)},alias:{count:Number(p[2]),enabled:flag(6)},observed:Number(p[3])}}
function compare(fn,args,control){if(control==='panic')assert.throws(()=>fn(...args),e=>e.constructor===Error&&e.message==='Rust panic');else assert.deepEqual(fn(...args),control)}
let checks=0;
for(const [kind,requests,native,manifest] of [
 ['snapshot',cases,c.native_snapshot,c.snapshot_manifest],
 ['rewrite',cases.flatMap(args=>[false,true].map(choose=>[...args,choose])),c.native_rewrite,c.rewrite_manifest]]){
 const input=requests.map(a=>a.join(' ')).join('\n')+'\n';
 const rows=run(native,[],input);const reference=run(c.checker,['llbc',c.llbc,manifest],requests.map(a=>'0 '+a.join(' ')).join('\n')+'\n');
 assert.equal(rows.length,requests.length);assert.equal(reference.length,requests.length);
 for(let i=0;i<requests.length;i++){
  const e=expected(rows[i]);assert.deepEqual(reference[i]==='panic'?'panic':JSON.parse(reference[i]),e);
  compare(kind==='snapshot'?snapshot.snapshot:rewrite.rewrite,requests[i],e);
  if(kind==='rewrite')compare(legacy.rewrite,requests[i],e);checks++;
 }
}
assert.equal(checks,48);assert.deepEqual(snapshot.empty(),{});
const refEmpty=run(c.checker,['llbc',c.llbc,c.snapshot_manifest],'1\n');assert.deepEqual(JSON.parse(refEmpty[0]),{});
const r=snapshot.snapshot(7,true);r.before.count=99;assert.equal(r.alias.count,7);
for(const choose of [false,true]){const a=rewrite.rewrite(-0,true,choose),b=legacy.rewrite(-0,true,choose);assert(Object.is(a.observed,b.observed));assert(Object.is(a.alias.count,b.alias.count))}
let touched=0;const hostile={valueOf(){touched++;return 1}};assert.throws(()=>rewrite.rewrite(4294967295,true,hostile),TypeError);assert.equal(touched,0);
assert.deepEqual(Object.keys(snapshot).sort(),['empty','snapshot']);assert.deepEqual(Object.keys(rewrite),['rewrite']);
console.log('48 fresh LLBC record snapshots/nested updates matched Core, Oxc and native Rust, with a legacy control and boundary checks.');

const keyword=await import(pathToFileURL(c.keyword)),keywordLegacy=await import(pathToFileURL(c.keyword_legacy));
const keywordCases=[];for(const n of [0,1,0xfffffffe,0xffffffff])for(const flag of [false,true])keywordCases.push([n,flag]);
const keywordRows=run(c.keyword_native,[],keywordCases.map(a=>a.join(' ')).join('\n')+'\n');
const keywordRef=run(c.checker,['llbc',c.keyword_llbc,c.keyword_manifest],keywordCases.map(a=>'0 '+a.join(' ')).join('\n')+'\n');
assert.equal(keywordRows.length,8);assert.equal(keywordRef.length,8);
for(let i=0;i<keywordCases.length;i++){
 const [n,flag]=keywordCases[i];const row=keywordRows[i];const value=row==='panic'?'panic':{type:Number(row.split(' ')[0]),default:row.split(' ')[1]==='true'};
 assert.deepEqual(keywordRef[i]==='panic'?'panic':JSON.parse(keywordRef[i]),value);compare(keyword.keywords,[n,flag],value);compare(keywordLegacy.keywords,[n,flag],value);
}
assert.deepEqual(Object.keys(keyword),['keywords']);console.log('8 reserved-field-name cases matched native Rust, Core/Oxc and the legacy emitter.');
