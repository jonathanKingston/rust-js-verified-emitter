// Lightweight guard tests against retained source-bound diagnostic receipts.
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {requireLoopAdapterRejection} from './aeneas_loop_rejections.mjs';
import {requireKernelFalseClaim} from './lean_rejection.mjs';
const receipt=JSON.parse(readFileSync(new URL('./fixtures/pr46-47-loop-adapter-refusals.json',import.meta.url)));
const current=JSON.parse(readFileSync(new URL('./fixtures/pr64-loop-result-adapter-refusals.json',import.meta.url)));
const hash=text=>createHash('sha256').update(text).digest('hex');
for(const [kind,row] of Object.entries(receipt.cases))test('exact retained loop adapter case '+kind,()=>{
 const file='/fresh/'+row.argv.at(-1).split('/').at(-1);
 const result={status:row.status,signal:row.signal,stdout:row.rawStreams.stdout.replaceAll(row.argv.at(-1),file),stderr:row.rawStreams.stderr};
 for(const stream of ['stdout','stderr'])assert.equal(hash(row.rawStreams[stream]),row[stream+'Sha256']);
 requireLoopAdapterRejection(result,kind,file,row.mutatedSource);
 for(const patch of [{status:0},{status:2},{status:124},{status:125},{status:137},{status:null},{signal:'SIGKILL'},{error:new Error('spawn')},{stdout:result.stdout+'\nout of memory'},{stderr:'maximum number of heartbeats'},{stdout:'error: unsolved goals\n⊢ False'}])assert.throws(()=>requireLoopAdapterRejection({...result,...patch},kind,file,row.mutatedSource));
 assert.throws(()=>requireLoopAdapterRejection(result,kind,file,row.mutatedSource+' '));
 assert.throws(()=>requireLoopAdapterRejection(result,'unknown',file,row.mutatedSource));
 if(kind!=='decoder')assert.throws(()=>requireKernelFalseClaim(result,'global matcher stays narrow'));
});
test('captured adapter mutations match the actual current test-only source',()=>{
 const cases=[['swap','AeneasLoopStateTests.lean','.cont [n1, b, a]','.cont [n1, a, b]'],['unused-effect','AeneasLoopStateTests.lean','let _unused ← value + 1#u32','let _unused := value'],['result','AeneasLoopResultTests.lean','.done (.uint a)','.done (.uint b)'],['decoder','AeneasLoopResultTests.lean','| .uint value => some value','| .uint value => some 0#u32']];
 for(const [kind,file,from,to] of cases){const source=readFileSync(new URL('../proof/'+file,import.meta.url),'utf8');assert.equal(source.split(from).length,2);assert.equal(source.replace(from,to),(current.cases[kind]??receipt.cases[kind]).mutatedSource)}
});

test('fresh byte-variant result captures keep source/model/positive identities and strict guards',()=>{
 assert.deepEqual(Object.keys(current.cases).sort(),['decoder','result']);
 for(const[model,row]of Object.entries(current.models))assert.equal(hash(readFileSync(new URL('../proof/'+model+'.lean',import.meta.url),'utf8')),row.sourceSha256);
 assert.equal(hash(readFileSync(new URL('../proof/AeneasLoopResultTests.lean',import.meta.url),'utf8')),current.positiveSourceSha256);
 for(const[kind,row]of Object.entries(current.cases)){
  assert.equal(row.positive.requiredLedgers,4);assert.equal(row.positive.sourceSha256,current.positiveSourceSha256);
  const file='/fresh/CurrentResultTests.lean',result={status:row.status,signal:row.signal,stdout:row.rawStreams.stdout.replaceAll(row.argv.at(-1),file),stderr:row.rawStreams.stderr};
  assert.equal(row.error,null);for(const stream of['stdout','stderr'])assert.equal(hash(row.rawStreams[stream]),row[stream+'Sha256']);
  requireLoopAdapterRejection(result,kind,file,row.mutatedSource);
  if(kind==='result')assert.throws(()=>requireKernelFalseClaim(result,'global matcher stays narrow for current result'));
  for(const patch of[{status:0},{status:2},{status:137},{signal:'SIGKILL'},{error:new Error('spawn')},{stdout:result.stdout+'out of memory'},{stdout:'error: unknown constant'}])assert.throws(()=>requireLoopAdapterRejection({...result,...patch},kind,file,row.mutatedSource));
  assert.throws(()=>requireLoopAdapterRejection(result,kind,file,row.mutatedSource+' '));
 }
});
