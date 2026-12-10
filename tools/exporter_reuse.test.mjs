// Lightweight guard tests only; no compiler/Lean proof jobs are launched.
import {test} from 'node:test';import assert from 'node:assert/strict';
import {readFileSync,mkdtempSync,writeFileSync,rmSync} from 'node:fs';
import {createHash} from 'node:crypto';import {tmpdir} from 'node:os';import {join} from 'node:path';
import {requireBatchSuccess,requireBadBatch,requirePositiveRequest,requireFailedRequest,requireAbsent,requireThreeRequestReport} from './exporter_reuse.mjs';
const nullFailure={status:1,signal:null,stdout:'',stderr:"uncaught exception: expected JSON array, got 'null'\n"};
const request=['Counter','ScalarConformance.missing_reuse_fixture','out.json','out.lean','out.json'];
const missing={exit_code:1,error:'Unknown constant `ScalarConformance.missing_reuse_fixture`'};
test('bad batch accepts only the captured exact checking process',()=>{
 requireBadBatch(nullFailure,'json-array');
 for(const status of [0,2,124,125,137,null])assert.throws(()=>requireBadBatch({...nullFailure,status},'json-array'));
 assert.throws(()=>requireBadBatch({...nullFailure,signal:'SIGKILL'},'json-array'));
 assert.throws(()=>requireBadBatch({...nullFailure,error:new Error('ENOENT')},'json-array'));
 assert.throws(()=>requireBadBatch(nullFailure,'unknown'));
});
test('resource and arbitrary exception text in either stream never counts',()=>{
 for(const message of ['out of memory','maximum number of heartbeats','stack overflow','killed','uncaught exception: unknown failure','expected JSON array']){
  assert.throws(()=>requireBadBatch({...nullFailure,stdout:message},'json-array'));
  assert.throws(()=>requireBadBatch({...nullFailure,stderr:nullFailure.stderr+message},'json-array'));
  assert.throws(()=>requireBadBatch({...nullFailure,stderr:message},'json-array'));
 }
});
test('successful batch process remains distinct from request exit codes',()=>{
 requireBatchSuccess({status:0,signal:null,stdout:'',stderr:''});
 for(const patch of [{status:1},{status:137},{signal:'SIGABRT'},{error:new Error('spawn')},{stdout:'out of memory'},{stderr:'uncaught exception: unknown'}])assert.throws(()=>requireBatchSuccess({status:0,signal:null,stdout:'',stderr:'',...patch}));
});
test('refused request requires exact identity and logical request status',()=>{
 requireFailedRequest(missing,request,'missing-constant');
 for(const exit_code of [0,2,124,125,137,'1',null])assert.throws(()=>requireFailedRequest({...missing,exit_code},request,'missing-constant'));
 assert.throws(()=>requireFailedRequest(missing,[...request.slice(0,1),'Other.missing_reuse_fixture',...request.slice(2)],'missing-constant'));
 assert.throws(()=>requireFailedRequest(missing,['Counter','bad\nname',...request.slice(2)],'missing-constant'));
 assert.throws(()=>requireFailedRequest({...missing,status:1},request,'missing-constant'));
});
test('appended resource failures and unrelated caught exceptions never count',()=>{
 for(const error of ['unknown issue','missing something','outside current admission','out of memory',missing.error+'\nout of memory',missing.error+'\nuncaught exception: unknown'])assert.throws(()=>requireFailedRequest({...missing,error},request,'missing-constant'));
 const product=['LoopProofSource','LoopProof.record_loop','product.json','Product.lean','product.json','--closed-calls'];
 const refusal={exit_code:1,error:'public product signatures are outside current admission'};requireFailedRequest(refusal,product,'public-product');
 assert.throws(()=>requireFailedRequest({...refusal,error:refusal.error+'\nmaximum memory'},product,'public-product'));
 assert.throws(()=>requireFailedRequest(refusal,request,'public-product'));
});
test('positive request entries cannot hide errors',()=>{
 requirePositiveRequest({exit_code:0,error:''},'positive');
 for(const entry of [{exit_code:1,error:''},{exit_code:0,error:'out of memory'},{exit_code:0,error:'',extra:true}])assert.throws(()=>requirePositiveRequest(entry,'positive'));
});
test('each paired artifact and report is checked for stale output',()=>{
 const dir=mkdtempSync(join(tmpdir(),'reuse-absence-'));const paths=['report.json','out.json','out.lean'].map(p=>join(dir,p));
 try{requireAbsent(paths,'control');for(const p of paths){writeFileSync(p,'stale');assert.throws(()=>requireAbsent(paths,'control'));rmSync(p)}}finally{rmSync(dir,{recursive:true,force:true})}
});
test('historical process receipts are hash-bound to identical55 exporter source',()=>{
 const fixture=JSON.parse(readFileSync(new URL('./fixtures/pr55-reuse-refusals.json',import.meta.url)));
 const hash=bytes=>createHash('sha256').update(bytes).digest('hex');
 assert.equal(fixture.currentExporterHash,hash(readFileSync(new URL('./fixtures/pr55-history/ExportAeneasScalar.lean.txt',import.meta.url))));assert.equal(fixture.sourceRevision,'850a3d3eb9681aa7de832ca892950929e0070bf0');assert.equal(fixture.rows.length,8);
 for(const row of fixture.rows){for(const key of ['stdout','stderr'])assert.equal(hash(row.streams[key]),row[key+'Sha256']);requireBadBatch({status:row.status,signal:row.signal,...row.streams},row.inputSummary.kind==='null'?'json-array':'shape-or-module')}
 const r=fixture.retainedPublicProductReport;requireFailedRequest(r.report[1],r.requests[1],'public-product');
});
test('historical fresh55 calibration binds its process/report and frozen guard',()=>{
 const fixture=JSON.parse(readFileSync(new URL('./fixtures/pr55-reuse-refusals.json',import.meta.url)));
 const fresh=fixture.fresh55;const hash=bytes=>createHash('sha256').update(bytes).digest('hex');
 assert.equal(fresh.sourceRevision,'a5680a26813ea3585d47927a60734980c14076f4');
 assert.equal(fresh.exporterSourceSha256,hash(readFileSync(new URL('./fixtures/pr55-history/ExportAeneasScalar.lean.txt',import.meta.url))));
 assert.equal(fresh.driverSourceSha256,hash(readFileSync(new URL('./fixtures/pr55-history/RunAeneasScalar.lean.txt',import.meta.url))));
 assert.equal(fresh.guardSourceSha256,hash(readFileSync(new URL('./fixtures/pr55-history/exporter_reuse.mjs.txt',import.meta.url))));
 const batch=fresh.processes.find(row=>row.label==='missing-batch');
 requireBatchSuccess({status:batch.status,signal:null,stdout:batch.stdout,stderr:batch.stderr});
 requirePositiveRequest(fresh.missingReport[0],'fresh before');
 requireFailedRequest(fresh.missingReport[1],fresh.missingRequests[1],'missing-constant');
 requirePositiveRequest(fresh.missingReport[2],'fresh after');
 for(const row of fresh.harnessProcesses){assert.equal(row.status,0);assert.equal(row.stderr,'');assert.match(row.stdout,/isolated kernel checks, failure recovery and batch admission checks passed/)}
 assert.equal(fresh.independentPositiveKernelChecks,4);
 assert.deepEqual(fresh.kernelArgs,['-j1','-M4096','-DElab.async=false','-DwarningAsError=true']);
});

test('normal process success cannot replace the complete three-entry logical report',()=>{
 const requests=[['Counter','ScalarConformance.chain','0.json','0.lean','0.json'],request,['Counter','ScalarConformance.noop','2.json','2.lean','2.json']];
 const positive={exit_code:0,error:''},report=[positive,missing,positive];
 requireThreeRequestReport(report,requests,'missing-constant');
 for(const results of[null,{},[],report.slice(0,2),[...report,positive],[positive,positive,positive],[positive,missing], [positive,missing,{exit_code:0,error:'maximum memory'}],[positive,{...missing,exit_code:'1'},positive],[positive,{...missing,status:1},positive]])assert.throws(()=>requireThreeRequestReport(results,requests,'missing-constant'));
 assert.throws(()=>requireThreeRequestReport(report,requests.slice(0,2),'missing-constant'));
});
