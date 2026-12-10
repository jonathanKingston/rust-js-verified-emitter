import assert from 'node:assert/strict';
import {test} from 'node:test';
import {mkdtempSync,writeFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';import {join} from 'node:path';
import {requireReferenceStepLimit,requireLoopRefusal} from './loop_rejection_checks.mjs';
const normal=stderr=>({status:1,signal:null,stdout:'',stderr});
test('reference budget accepts only its normal exact diagnostic',()=>{
 const r=normal('scalar unit check: reference execution: StepLimit\n');requireReferenceStepLimit(r);
 for(const patch of [{status:0},{status:2},{status:137},{signal:'SIGKILL'},{error:new Error('spawn')},{stdout:'out of memory'},{stderr:r.stderr+'out of memory'},{stderr:'scalar unit check: reference execution: Trap(Overflow)\n'},{stderr:''}])assert.throws(()=>requireReferenceStepLimit({...r,...patch}));
});
test('compiler refusals exclude process failures and require both output files absent',()=>{
 const dir=mkdtempSync(join(tmpdir(),'loop-refusal-')),outputs=[join(dir,'x.mjs'),join(dir,'x.d.mts')],reason='scalar unit refused: duplicate u32 switch tag';
 try {const r=normal(reason+'\n');requireLoopRefusal(r,'case',reason,outputs);
 for(const patch of [{status:0},{status:2},{status:124},{signal:'SIGTERM'},{stdout:'memory allocation failed'},{stderr:'wrong\n'},{stderr:reason+'\ninternal compiler error'}])assert.throws(()=>requireLoopRefusal({...r,...patch},'case',reason,outputs));
 for(const output of outputs){writeFileSync(output,'unexpected');assert.throws(()=>requireLoopRefusal(r,'case',reason,outputs));rmSync(output);}
 } finally {rmSync(dir,{recursive:true,force:true});}
});
test('retained current extracted-loop receipts bind seven refusals and one reference budget',async()=>{
 const {readFileSync}=await import('node:fs');
 const receipt=JSON.parse(readFileSync(new URL('./fixtures/pr42-43-loop-refusals.json',import.meta.url)));
 assert.equal(receipt.cases.length,8);
 const reasons={'bad-continue':'loop jump has no target','bad-break':'loop jump has no target','duplicate-tag':'duplicate u32 switch tag','missing-fallback':'u32 switch requires fallback','unknown-arm':'unknown or unselected u32 switch branch','wide-tag':'invalid u32 switch tag','uninitialized':'uninitialized record/scalar local'};
 for(const row of receipt.cases){const {error,...result}=row;assert.equal(error,null);assert.match(row.inputHash,/^[a-f0-9]{64}$/);
  if(row.label==='reference-budget')requireReferenceStepLimit(result);
  else {assert(Object.hasOwn(reasons,row.label));requireLoopRefusal(result,row.label,'scalar unit refused: '+reasons[row.label],[]);assert.equal(row.artifacts.length,2);assert(row.artifacts.every(x=>x.exists===false));}
 }
});
