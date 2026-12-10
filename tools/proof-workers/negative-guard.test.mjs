// Dummy processes and source-format strings only: never actual Lean proof jobs.
import{test}from'node:test';import assert from'node:assert/strict';import fs from'node:fs';import{join,dirname}from'node:path';import{tmpdir}from'node:os';import{fileURLToPath}from'node:url';
import{diagnosticTracker}from'./diagnostics.mjs';import{classifyFailure}from'./runtime-outcomes.mjs';import{resourceDiagnostic,infrastructureDiagnostic}from'./diagnostic-patterns.mjs';import{runPool}from'./pool.mjs';
const here=dirname(fileURLToPath(import.meta.url)),expected='uncaught exception: unsupported or erased nominal functional type: Aeneas.Std.U64',plain='Counter translation validation rejected the JavaScript module.';
const runtime={status:1,argv:['--run','RunAeneasScalar.lean','Counter','Refusal.wide'],identity:{role:'runtime',namespace:'verify_compilation_unit.py'}};
const kernel={status:1,argv:['Artifact.lean'],identity:{role:'kernel',namespace:'build'}};
test('only actual final1 admits any expected negative; real regex strings are recognized',()=>{
 assert.equal(classifyFailure(runtime,expected,false),'admission/unsupported-width');assert.equal(classifyFailure(kernel,'error: Tactic `rfl` failed',true),'kernel/checking-rejection');
 for(const status of[0,2,124,125,126,127,137,null]){assert.equal(classifyFailure({...runtime,status},expected,false),null);if(status!==0)assert.equal(classifyFailure({...kernel,status},'error: Tactic `rfl` failed',true),null);}
 for(const text of['out-of-memory','out of memory','out-\nof-memory'])assert(resourceDiagnostic.test(text));assert(infrastructureDiagnostic.test('object file /owned/Missing.olean does not exist'));
 const counter={status:1,argv:['--run','ValidateCounterMain.lean'],identity:{role:'runtime',namespace:'test_validation.py'}};assert.equal(classifyFailure(counter,plain,false),'admission/counter-translation');assert.equal(classifyFailure({...counter,argv:['--run','ValidateCounterMainXlean']},plain,false),null);assert.equal(classifyFailure({...counter,identity:{...counter.identity,namespace:'test_validation_other.py'}},plain,false),null);
 const meta={status:1,argv:['--run','RunAeneasScalar.lean','EmptySource','EmptySource.empty','bad-meta-0.json'],identity:{role:'runtime',namespace:'empty_records.mjs'}};assert.equal(classifyFailure(meta,'uncaught exception: nominal metadata version mismatch',false),'admission/nominal-metadata');assert.equal(classifyFailure({...meta,argv:meta.argv.map(x=>x.replace('bad-meta-0.json','bad-meta-0Xjson'))},'uncaught exception: nominal metadata version mismatch',false),null);
});
test('resource spellings latch across every chunk boundary on either stream after expected markers',()=>{
 for(const stream of['stdout','stderr'])for(const text of['out-of-memory','out of memory'])for(let cut=1;cut<text.length;cut++){
  const d=diagnosticTracker(runtime);d.observe(expected+'\n',stream==='stdout'?'stderr':'stdout');d.observe(text.slice(0,cut),stream);d.observe(text.slice(cut),stream);d.finish();assert.equal(d.resource,true);assert.equal(d.classify(runtime),null);
 }
});
test('extra unexpected uncaught lines are sticky across streams/chunks and final unterminated lines',()=>{
 const extra='uncaught exception: interpreter crashed unexpectedly';
 for(const stream of['stdout','stderr'])for(let cut=1;cut<extra.length;cut++)for(const order of[0,1]){
  const d=diagnosticTracker(runtime),admit=()=>d.observe(expected+'\n',stream==='stdout'?'stderr':'stdout'),bad=()=>{d.observe(extra.slice(0,cut),stream);d.observe(extra.slice(cut),stream);};if(order===0){admit();bad();}else{bad();d.observe('\n',stream);admit();}d.finish();assert.equal(d.unexpectedUncaught,true);assert.equal(d.fatalTool,true);assert.equal(d.classify(runtime),null);
 }
 for(const diagnostic of[expected+'\n'+extra,extra+'\n'+expected,'note\n'+expected,'garbage '+expected])assert.equal(classifyFailure(runtime,diagnostic,false),null);
 const d=diagnosticTracker(kernel);d.observe('error: Tactic `rfl` failed\n','stdout');d.observe(extra,'stderr');assert.equal(d.classify(kernel),null);
});
async function swallowed({kind='runtime',status=1,chunks}){
 const temp=fs.mkdtempSync(join(tmpdir(),'negative-guard-dummy-'));try{
  fs.mkdirSync(join(temp,'proof'));fs.mkdirSync(join(temp,'modules'));fs.mkdirSync(join(temp,'tools'));
  const entry=join(temp,'proof',kind==='counter'?'ValidateCounterMain.lean':kind==='runtime'?'RunAeneasScalar.lean':'Artifact.lean');fs.writeFileSync(entry,'def dummy := 1\n');fs.writeFileSync(join(temp,'modules/Counter.olean'),'opaque dummy module bytes');fs.writeFileSync(join(temp,'modules/Counter.lean'),'def dummy := 1\n');
  const fake=join(temp,'fake-lean.mjs');fs.writeFileSync(fake,'#!'+process.execPath+'\nconst chunks='+JSON.stringify(chunks)+';for(const[stream,text]of chunks){await new Promise(r=>process[stream].write(text,r));await new Promise(r=>setTimeout(r,5));}process.exitCode='+status+';\n');fs.chmodSync(fake,0o755);
  const argv=kind==='kernel'?[entry]:kind==='counter'?['--run',entry]:['--run',entry,'Counter','Refusal.wide'];
  const driver=join(temp,'tools',kind==='runtime'?'verify_compilation_unit.py':kind==='counter'?'test_validation.py':'kernel.py');fs.writeFileSync(driver,"require('node:child_process').spawnSync("+JSON.stringify(process.execPath)+','+JSON.stringify([join(here,'lean-launcher.mjs'),...argv])+",{stdio:'inherit'});process.exit(0);\n");
  const result=await runPool({version:1,env:{PROOF_REAL_LEAN:fake,PROOF_IDENTITY_DIRECTORY:join(temp,'identities'),PROOF_RUN_PREFIXES:'[]',PROOF_IMPORT_ROOTS:'[]',LEAN_PATH:join(temp,'modules')},tasks:[{id:'swallow',argv:[process.execPath,driver],cwd:temp,deps:[],locks:[],timeoutMs:5000}]},{directory:join(temp,'run'),sampleMs:20});return result;
 }finally{fs.rmSync(temp,{recursive:true,force:true});}
}
test('strict launcher invalidates swallowed2/124/125 despite matching kernel/runtime admission text',async()=>{
 for(const kind of['kernel','runtime','counter'])for(const status of[2,124,125]){
  const message=kind==='kernel'?'error: Tactic `rfl` failed\n':kind==='counter'?plain+'\n':expected+'\n';const r=await swallowed({kind,status,chunks:[['stderr',message]]});assert.equal(r.valid,false,kind+' '+status);assert(r.invocations.some(i=>i.status===status&&i.failureCategory===null),JSON.stringify(r));
 }
});
test('strict launcher keeps genuine1 controls but rejects later exceptions and hyphenated resources',async()=>{
 for(const kind of['runtime','counter']){const message=kind==='counter'?plain+'\n':expected+'\n';const ok=await swallowed({kind,chunks:[['stderr',message]]});assert.equal(ok.valid,true,JSON.stringify(ok));
  const extra=await swallowed({kind,chunks:[['stderr',message],['stdout','uncaught excep'],['stdout','tion: unexpected failure']]});assert.equal(extra.valid,false);
 }
 for(const stream of['stdout','stderr']){const r=await swallowed({kind:'kernel',chunks:[['stderr','error: Tactic `rfl` failed\n'],[stream,'out-of-'],[stream,'memory\n']]});assert.equal(r.valid,false);}
});

test('all known strict-helper resource/startup/signal families invalidate either stream across chunks',()=>{
 const messages=['failed to allocate','unable to allocate','resource temporarily unavailable','stack exhausted','recursion limit','heartbeats have been exhausted','heartbeats limit has been reached','memory allocation error','allocation failure','overflowed its stack','excessively deep recursion','timed out','timeout exceeded','time limit exceeded','failed to start','failed to spawn','failed to execute','failed to load','failed to initialize','failed to open','cannot execute','cannot load','cannot open','unable to load','unable to open','permission denied','unknown package Missing','object file Missing.olean not found','incompatible olean version','incompatible object','failed to read Missing.olean','invalid header','invalid object file','Killed','segmentation fault','bus error','illegal instruction','aborted','panicked at source','internal compiler error','internal Lean error','fatal error'];
 for(const message of messages)for(const stream of['stdout','stderr'])for(const cut of[1,Math.floor(message.length/2),message.length-1]){
  const d=diagnosticTracker(kernel);d.observe('Artifact.lean:1:1: error: Tactic `rfl` failed\n',stream==='stdout'?'stderr':'stdout');d.observe(message.slice(0,cut),stream);d.observe(message.slice(cut),stream);assert.equal(d.classify(kernel),null,message+' '+stream+' '+cut);assert(d.resource||d.infrastructure||d.fatalTool,message);
 }
});
