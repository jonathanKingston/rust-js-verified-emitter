// Handbuilt Core record semantics compared with independent Rust/legacy controls.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {pathToFileURL} from 'node:url';
const [native,...modules]=process.argv.slice(2);
const cases=[];
for(const n of [0,1,7,9,0x7fffffff,0x80000000,0xfffffffe,0xffffffff])for(const enabled of [false,true])cases.push([n,enabled]);
const result=spawnSync(native,[],{input:cases.map(c=>c.join(' ')).join('\n')+'\n',encoding:'utf8'});
assert.equal(result.status,0,result.stderr);
const rows=result.stdout.trim().split('\n');assert.equal(rows.length,16);
for(const file of modules){
 const m=await import(pathToFileURL(file));
 for(let i=0;i<cases.length;i++){
  const [n,enabled]=cases[i];
  if(rows[i]==='panic')assert.throws(()=>m.snapshot(n,enabled),e=>e.constructor===Error&&e.message==='Rust panic');
  else{
   const fields=rows[i].split(' ');assert.equal(fields.length,7);const numbers=fields.slice(0,4).map(Number);const flags=fields.slice(4).map(flag=>{assert(['true','false'].includes(flag));return flag==='true'});
   const r=m.snapshot(n,enabled);
   const expected={before:{count:numbers[0],enabled:flags[0]},after:{count:numbers[1],enabled:flags[1]},alias:{count:numbers[2],enabled:flags[2]},observed:numbers[3]};
   assert.deepEqual(r,expected);
   assert.notEqual(r.before,r.alias);r.before.count=123;assert.equal(r.alias.count,n);assert.equal(r.after.count,n+1);
  }
 }
 assert.deepEqual(m.empty(),{});assert.notEqual(m.empty(),m.empty());
 assert(Object.is(m.snapshot(-0,true).before.count,-0));
 let touched=0;const hostile={valueOf(){touched++;return 1}};
 assert.throws(()=>m.snapshot(hostile,true),RangeError);assert.throws(()=>m.snapshot(1,hostile),TypeError);assert.throws(()=>m.snapshot(4294967295,hostile),TypeError);assert.equal(touched,0);
 assert.deepEqual(Object.keys(m).sort(),['empty','snapshot']);
}
console.log('16 record snapshots matched independent native Rust in Core/Oxc and the legacy emitter; copy isolation and boundary checks passed.');
