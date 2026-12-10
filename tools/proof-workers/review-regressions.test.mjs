// Review blockers: no real proof invocation or benchmark in these tests.
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {mkdtempSync,mkdirSync,writeFileSync,readFileSync,rmSync,chmodSync,realpathSync} from 'node:fs';
import {join,dirname,resolve} from 'node:path';
import {tmpdir} from 'node:os';
import {fileURLToPath} from 'node:url';
import {execFileSync} from 'node:child_process';
import {literalIncludes} from './lean-inputs.mjs';
import {normalizeInput} from './normalize-inputs.mjs';
import {canonical,fileIdentity,invocationIdentity,resolveInputs,exactMultiset,hash} from './identities.mjs';
import {classifyFailure} from './runtime-outcomes.mjs';
import {compareRuns} from './compare.mjs';
import {prepare} from './prepare.mjs';
import {fingerprint} from './fingerprint-prepared.mjs';
import {runPool} from './pool.mjs';
const here=dirname(fileURLToPath(import.meta.url)),root=resolve(process.env.PROOF_WORKERS_TEST_SOURCE??resolve(here,'../..'));
const area=()=>mkdtempSync(join(tmpdir(),'proof-review-dummy-'));

test('exact ExportAeneasScalar generator strings do not become include_str files',()=>{
 const source=readFileSync(join(root,'proof/ExportAeneasScalar.lean'),'utf8');
 assert(source.includes('= include_str " ++ reprStr reference ++'));
 assert.deepEqual(literalIncludes(source),[]);
});
test('nested comments, escaped and raw strings are skipped; actual adjacent includes decode',()=>{
 const text=String.raw`/- outside /- include_str "bad1" -/ still comment -/
 def quoted := "include_str \"bad2\""
 def raw := r##"include_str "bad3""##
 def raw2 := r#"/- include_str "bad4" -/"#
 #check «include_str»
 def a := include_str /- nested /- note -/ comment -/ "bytes.txt"
 def b := include_str -- next line
 r#"raw bytes.txt"#
 `;
 assert.deepEqual(literalIncludes(text).map(t=>t.value),['bytes.txt','raw bytes.txt']);
 assert.throws(()=>literalIncludes('def a := include_str ("not-supported")'),/supported literal/);
 assert.throws(()=>literalIncludes(String.raw`def a := include_str "\q"`),/cannot be decoded/);
});
test('literal include resolves relative to Lean file directory, not unrelated cwd',()=>{
 const temp=area();try{const src=join(temp,'source');mkdirSync(src);writeFileSync(join(src,'bytes.txt'),'exact');writeFileSync(join(src,'Input.lean'),'def a := include_str "bytes.txt"');
 const result=resolveInputs([join(src,'Input.lean')],{LEAN_PATH:'',PROOF_IMPORT_ROOTS:'[]'},temp);
 assert(result.inputs.includes(join(src,'bytes.txt')));
 }finally{rmSync(temp,{recursive:true,force:true});}
});
test('directory prefix boundaries and observable Lean/JS/text literals remain exact',()=>{
 assert.equal(canonical('/run/a-other/x',[['/run/a','%RUN%']]),'/run/a-other/x');
 assert.equal(canonical('--root=/run/a/dir',[['/run/a','%RUN%']]),'--root=%RUN%/dir');
 for(const ext of ['lean','mjs','rs','txt','json']){
  const a=Buffer.from(ext==='lean'?'def payload : String := "/run/a/source/observable"':'"/run/a/source/observable"');
  const b=Buffer.from(ext==='lean'?'def payload : String := "/run/b/source/observable"':'"/run/b/source/observable"');
  assert.notEqual(hash(normalizeInput('payload.'+ext,a,[['/run/a/source','%SOURCE%']]).bytes),hash(normalizeInput('payload.'+ext,b,[['/run/b/source','%SOURCE%']]).bytes),ext);
 }
});
test('only actual Lean provenance/include and LLBC metadata spans normalize',()=>{
 const a=Buffer.from('/-- Source: \'/run/a/source/input.rs\', lines 1:0-2:0 -/\ndef bytes := include_str "/run/a/source/data.txt"\n');
 const b=Buffer.from(a.toString().replaceAll('/run/a/source','/run/b/source'));
 const na=normalizeInput('Model.lean',a,[['/run/a/source','%SOURCE%']]),nb=normalizeInput('Model.lean',b,[['/run/b/source','%SOURCE%']]);
 assert.equal(hash(na.bytes),hash(nb.bytes));assert.equal(na.edits.length,2);
 const json=where=>Buffer.from(JSON.stringify({charon_version:'0.1.336',translated:{files:[{name:{Local:where+'/input.rs'}}]},payload:where+'/observable'}));
 const ja=normalizeInput('unit.llbc',json('/run/a'),[['/run/a','%RUN%']]),jb=normalizeInput('unit.llbc',json('/run/b'),[['/run/b','%RUN%']]);
 assert.equal(ja.edits[0].pointer,'/translated/files/0/name/Local');assert.notEqual(hash(ja.bytes),hash(jb.bytes));
});
test('artifact comparison rejects literal forgery even if old canonical metadata is held fixed',()=>{
 const temp=area();try{
  const a=Buffer.from('export const p="/run/a/source/observable";'),b=Buffer.from('export const p="/run/b/source/observable";');
  const pa=join(temp,'a'),pb=join(temp,'b');writeFileSync(pa,a);writeFileSync(pb,b);
  const report=(raw,path,prefix,kind)=>({manifest:{kind,sourceTreeHash:'tree',buildHash:'build',toolingHashes:[],preparedImportIdentity:'deps',requiredSuiteFamilies:[]},result:{valid:true,completed:[],invocations:[{identity:{source:'same'},checkId:'same',complete:true,status:0}]},prefixes:[[prefix,'%SOURCE%']],buildArtifacts:[{path:'dist/payload.mjs',rawSha256:hash(raw),canonicalSha256:'forged-same',rawBlob:path,role:'raw'}]});
  assert.equal(compareRuns(report(a,pa,'/run/a/source','original-serial-build-candidate'),report(b,pb,'/run/b/source','complete-pooled-build-candidate')).equivalent,false);
 }finally{rmSync(temp,{recursive:true,force:true});}
});
test('input literal forgery and cwd changes alter strict identities',()=>{
 const temp=area();try{
  const one=join(temp,'one'),two=join(temp,'two');mkdirSync(one);mkdirSync(two);
  const a=join(one,'Input.lean'),b=join(two,'Input.lean');writeFileSync(a,`def payload : String := "${one}/observable"`);writeFileSync(b,`def payload : String := "${two}/observable"`);
  assert.notEqual(fileIdentity(a,[[one,'%SOURCE%']]).canonicalSha256,fileIdentity(b,[[two,'%SOURCE%']]).canonicalSha256);
  const env={LEAN_PATH:'',PROOF_IMPORT_ROOTS:'[]',PROOF_RUN_PREFIXES:'[]'};
  assert.notEqual(invocationIdentity({argv:[a],env,cwd:one,namespace:'test'}).checkId,invocationIdentity({argv:[a],env,cwd:two,namespace:'test'}).checkId);
 }finally{rmSync(temp,{recursive:true,force:true});}
});
test('stub Lake bridge preserves original bundle cwd; outside phase preserves snapshot cwd',()=>{
 const temp=area();try{
  const bundle=join(temp,'bundle');mkdirSync(join(bundle,'backends/lean'),{recursive:true});mkdirSync(join(temp,'modules'));
  const fake=join(temp,'fake-lake');writeFileSync(fake,'#!/bin/sh\nif [ "$1" = env ]; then shift; fi\nexec "$@"\n');chmodSync(fake,0o755);
  const imports=join(temp,'imports.json');writeFileSync(imports,JSON.stringify(fingerprint({toolFiles:[fake],importRoots:[]})));
  const directory=join(temp,'run'),manifest=prepare({source:root,directory,bundle,realLean:fake,realLake:fake,nodeModules:join(temp,'modules'),preparedImportManifest:imports,mode:'original-serial'});
  const env={...process.env,...manifest.tasks[0].env};
  const out=script=>execFileSync('/bin/bash',[join(directory,'adapters',script),process.execPath,'-e','process.stdout.write(process.cwd())'],{env,encoding:'utf8'});
  assert.equal(out('outside-lake.sh'),realpathSync(join(directory,'source')));assert.equal(out('with-env.sh'),realpathSync(join(bundle,'backends/lean')));
 }finally{rmSync(temp,{recursive:true,force:true});}
});
test('runtime IO admission is narrowly classified; unknown interpreter/codegen failure is not',()=>{
 const rec={status:1,argv:['--run','RunAeneasScalar.lean','Counter','Refusal.wide'],identity:{role:'runtime',namespace:'verify_compilation_unit.py'}};
 assert.equal(classifyFailure(rec,'uncaught exception: unsupported or erased nominal functional type: Aeneas.Std.U64',false),'admission/unsupported-width');
 assert.equal(classifyFailure(rec,'uncaught exception: interpreter/codegen failed',false),null);
 assert.equal(classifyFailure({...rec,argv:['--run','Dummy.lean']},'uncaught exception: arbitrary',false),null);
 const a={checkId:'id',identity:{},status:0,axiomLedgerLines:['theorem depends on axioms: [propext]']};
 assert.notDeepEqual(exactMultiset([a]),exactMultiset([{...a,axiomLedgerLines:['theorem depends on axioms: [sorryAx]']}]));
});
test('fatal sampler decision terminates a worker that otherwise never completes',{timeout:3000},async()=>{
 const temp=area();try{
  const result=await runPool({version:1,tasks:[{id:'hang',argv:[process.execPath,'-e','setInterval(()=>{},1000)'],cwd:here,deps:[],locks:[]}]},{directory:join(temp,'run'),sampleMs:20,sampleFunction:()=>{throw Error('forced sampler failure');}});
  assert.equal(result.valid,false);assert.match(result.invalidReason,/sampler failed/);assert.throws(()=>process.kill(result.events.find(e=>e.kind==='started').pid,0));
 }finally{rmSync(temp,{recursive:true,force:true});}
});

test('strict launcher invalidates swallowed unknown runtime IO/codegen failure',async()=>{
 const temp=area();try{
  const fake=join(temp,'fake-lean');writeFileSync(fake,'#!/bin/sh\nprintf "uncaught exception: interpreter/codegen failed\\n"\nexit 1\n');chmodSync(fake,0o755);
  const input=join(temp,'Dummy.lean');writeFileSync(input,'def dummy := ()\n');
  const launcher=join(here,'lean-launcher.mjs');
  const driver=`require('node:child_process').spawnSync(${JSON.stringify(process.execPath)},[${JSON.stringify(launcher)},'--run',${JSON.stringify(input)}]);process.exit(0)`;
  const result=await runPool({version:1,env:{PROOF_REAL_LEAN:fake,PROOF_IDENTITY_DIRECTORY:join(temp,'identities'),PROOF_RUN_PREFIXES:'[]',PROOF_IMPORT_ROOTS:'[]'},tasks:[{id:'swallow',argv:[process.execPath,'-e',driver],cwd:temp,deps:[],locks:[],timeoutMs:3000}]},{directory:join(temp,'run'),sampleMs:20});
  assert.equal(result.valid,false);assert(result.invocations.some(r=>/unclassified runtime|fatal\/internal/.test(r.reason??'')));
 }finally{rmSync(temp,{recursive:true,force:true});}
});

test('exact normalization permits provenance-only difference but rejects Lean payload next to it',()=>{
 const text=where=>Buffer.from(`/-- Source: '${where}/source.rs', lines 1:0-2:0 -/\ndef payload : String := "${where}/observable"\n`);
 const a=normalizeInput('Model.lean',text('/run/a'),[['/run/a','%SOURCE%']]),b=normalizeInput('Model.lean',text('/run/b'),[['/run/b','%SOURCE%']]);
 assert.equal(a.edits.length,1);assert.equal(b.edits.length,1);assert.notEqual(hash(a.bytes),hash(b.bytes));
});

test('include payload extension never makes bytes imports/code or normalizable metadata',()=>{
 const temp=area();try{
  const one=join(temp,'one'),two=join(temp,'two');mkdirSync(one);mkdirSync(two);
  for(const dir of [one,two]){writeFileSync(join(dir,'Main.lean'),'def payload := include_str "Payload.lean"\n');writeFileSync(join(dir,'Payload.lean'),`-- Source: '${dir}/observable'\nimport Missing\n`);}
  const make=dir=>invocationIdentity({argv:[join(dir,'Main.lean')],cwd:dir,namespace:'test',env:{LEAN_PATH:'',PROOF_IMPORT_ROOTS:'[]',PROOF_RUN_PREFIXES:JSON.stringify([[dir,'%SOURCE%']])}});
  const a=make(one),b=make(two);assert.deepEqual(a.unresolvedImports,[]);assert.deepEqual(b.unresolvedImports,[]);assert.notEqual(a.checkId,b.checkId);
  assert.equal(a.inputHashes.find(i=>i.path.endsWith('Payload.lean')).normalizationEdits.length,0);
 }finally{rmSync(temp,{recursive:true,force:true});}
});
test('raw payload role wins if actual Lean source includes itself as bytes',()=>{
 const temp=area();try{
  const path=join(temp,'Main.lean');writeFileSync(path,`-- Source: '${temp}/observable'\ndef payload := include_str "Main.lean"\n`);
  const resolved=resolveInputs([path],{LEAN_PATH:'',PROOF_IMPORT_ROOTS:'[]'},temp);assert.equal(resolved.roles.get(path),'include-payload');assert(resolved.code.includes(path));
  assert.equal(fileIdentity(path,[[temp,'%RUN%']],{role:resolved.roles.get(path)}).normalizationEdits.length,0);
 }finally{rmSync(temp,{recursive:true,force:true});}
});

test('Lean output paths and runtime program arguments are not code by extension',()=>{
 const temp=area();try{
  const input=join(temp,'Main.lean'),output=join(temp,'Output.lean');writeFileSync(input,'def main := ()\n');writeFileSync(output,'import Missing\n');
  const env={LEAN_PATH:'',PROOF_IMPORT_ROOTS:'[]'};
  const ordinary=resolveInputs([input,'-o',output],env,temp);assert.deepEqual(ordinary.code,[input]);assert.deepEqual(ordinary.imports,[]);assert.equal(ordinary.roles.get(output),'opaque-data');
  const runtime=resolveInputs(['--run',input,output],env,temp);assert.deepEqual(runtime.code,[input]);assert.deepEqual(runtime.imports,[]);assert.equal(runtime.roles.get(output),'opaque-data');
 }finally{rmSync(temp,{recursive:true,force:true});}
});
test('artifact include-payload origin keeps .lean and .llbc bytes raw',async()=>{
 const{artifactManifest}=await import('./artifacts.mjs');const temp=area();try{
  for(const name of ['dist','proof/generated','target/browser-fixtures','target/aeneas-loop-proof','target/aeneas-loop-export'])mkdirSync(join(temp,name),{recursive:true});
  const path=join(temp,'dist','Payload.lean');writeFileSync(path,`-- Source: '${temp}/observable'\n`);
  const records=artifactManifest(temp,[[temp,'%RUN%']],{payloadPaths:[path]});const record=records.find(r=>r.path==='dist/Payload.lean');assert.equal(record.role,'include-payload');assert.equal(record.normalizationEdits.length,0);assert.equal(record.rawSha256,record.canonicalSha256);
 }finally{rmSync(temp,{recursive:true,force:true});}
});
test('internal or codegen failure never counts as a kernel checking rejection',()=>{
 const rec={status:1,identity:{role:'kernel'},argv:['Bad.lean']};
 for(const diagnostic of ['error: internal exception','error: codegen failure','error: failed to initialize interpreter'])assert.equal(classifyFailure(rec,diagnostic,true),null);
 assert.equal(classifyFailure(rec,'error: Type mismatch',true),'kernel/checking-rejection');
 assert.equal(classifyFailure(rec,'error: unsolved goals',true),'kernel/checking-rejection');
});


test('large checking output preserves an early error marker across chunk sizes',async()=>{
 const {diagnosticTracker}=await import('./diagnostics.mjs');
 const text="/owned/Artifact.lean:1047:2: error: Tactic `rfl` failed: equality lhs\n"+'x'.repeat(131072);
 for(const size of [text.length,65536,13,1]){
  const track=diagnosticTracker();for(let i=0;i<text.length;i+=size)track.observe(text.slice(i,i+size));
  assert.equal(track.checkingError,true);assert.equal(track.tail.length,32768);
  assert.equal(classifyFailure({status:1,identity:{role:'kernel'}},track.tail,track.checkingError),'kernel/checking-rejection');
 }
});
test('large output cannot erase sticky fatal, resource, or missing-import diagnostics',async()=>{
 const {diagnosticTracker}=await import('./diagnostics.mjs');
 for(const [marker,key] of [['error: internal exception','fatalTool'],['out of memory','resource'],["object file Missing.olean does not exist",'infrastructure']]){
  const track=diagnosticTracker();track.observe(marker+'\n'+'x'.repeat(131072));assert.equal(track[key],true);
  track.observe('tail');assert.equal(track[key],true);
 }
 const split=diagnosticTracker();split.observe('error: inter');split.observe('nal exception'+'x'.repeat(131072));assert.equal(split.fatalTool,true);
});

test('strict launcher retains oversized forged-certificate checking rejection and raw stdout',async()=>{
 const temp=area();try{
  const fake=join(temp,'fake-lean'),message='/owned/Artifact.lean:1047:2: error: Tactic `rfl` failed: equality lhs\n'+'x'.repeat(131072);
  writeFileSync(fake,'#!'+process.execPath+'\nprocess.stdout.write('+JSON.stringify(message)+',()=>process.exit(1));\n');chmodSync(fake,0o755);
  const input=join(temp,'Artifact.lean');writeFileSync(input,'example : True := by trivial\n');
  const launcher=join(here,'lean-launcher.mjs');
  const driver=`const r=require('node:child_process').spawnSync(${JSON.stringify(process.execPath)},[${JSON.stringify(launcher)},${JSON.stringify(input)}],{stdio:'ignore'});process.exit(r.status===1?0:2)`;
  const result=await runPool({version:1,env:{PROOF_REAL_LEAN:fake,PROOF_IDENTITY_DIRECTORY:join(temp,'identities'),PROOF_RUN_PREFIXES:'[]',PROOF_IMPORT_ROOTS:'[]'},tasks:[{id:'negative',argv:[process.execPath,'-e',driver],cwd:temp,deps:[],locks:[],timeoutMs:3000}]},{directory:join(temp,'run'),sampleMs:20});
  assert.equal(result.valid,true);assert.equal(result.invocations.length,1);assert.equal(result.invocations[0].failureCategory,'kernel/checking-rejection');
  const record=result.invocations[0];assert.equal(readFileSync(join(temp,'run/lean-invocations',record.id,'stdout.log'),'utf8'),message);assert.equal(record.stdoutSha256,hash(Buffer.from(message)));
 }finally{rmSync(temp,{recursive:true,force:true});}
});

test('runtime admission is latched before truncation; fatal evidence wins in either order',async()=>{
 const {diagnosticTracker}=await import('./diagnostics.mjs');
 const rec={status:1,argv:['--run','RunAeneasScalar.lean','Counter','Refusal.wide'],identity:{role:'runtime',namespace:'verify_compilation_unit.py'}};
 const admission='uncaught exception: unsupported or erased nominal functional type: Aeneas.Std.U64\n';
 const track=diagnosticTracker(rec);track.observe(admission+'x'.repeat(131072));assert.deepEqual([...track.admissionCategories],['admission/unsupported-width']);
 for(const parts of [[admission,'error: internal exception'],['error: internal exception',admission]]){
  const mixed=diagnosticTracker(rec);for(const part of parts)mixed.observe(part+'x'.repeat(131072));assert.equal(mixed.fatalTool,true);
 }
 for(const parts of [['error: Tactic `rfl` failed','out of memory'],['out of memory','error: Tactic `rfl` failed']]){
  const mixed=diagnosticTracker();for(const part of parts)mixed.observe(part+'x'.repeat(131072));assert.equal(mixed.resource,true);assert.equal(mixed.checkingError,true);
 }
});

test('exact pinned missing-declaration runtime diagnostic admits capitalized Lean wording only for its case',()=>{
 const rec={status:1,argv:['--run','RunAeneasScalar.lean','Counter','Fixture.missing'],identity:{role:'runtime',namespace:'verify_compilation_unit.py'}};
 const diagnostic='uncaught exception: Unknown constant `Fixture.missing`\n';
 assert.equal(classifyFailure(rec,diagnostic,false),'admission/missing-declaration');
 assert.equal(classifyFailure({...rec,argv:['--run','RunAeneasScalar.lean','Counter','Other.missing']},diagnostic,false),null);
 assert.equal(classifyFailure(rec,'uncaught exception: Unknown constant `Other.missing`',false),null);
 assert.equal(classifyFailure(rec,diagnostic+'error: internal exception',true),null);
});

test('logical input set identity ignores physical temporary-directory sort order',()=>{
 const temp=area();try{
  function make(name,sourceName,dataName){
   const base=join(temp,name),task=join(base,'task'),source=join(task,sourceName),data=join(task,dataName);mkdirSync(source,{recursive:true});mkdirSync(data,{recursive:true});
   const input=join(source,'Input.lean'),manifest=join(data,'requests.json');writeFileSync(input,'def input := 1\n');writeFileSync(manifest,'["same"]');
   return invocationIdentity({argv:[input,manifest],cwd:base,namespace:'permutation',env:{LEAN_PATH:'',PROOF_IMPORT_ROOTS:'[]',PROOF_RUN_PREFIXES:JSON.stringify([[base,'%RUN%']]),PROOF_TASK_TMP:task,PROOF_IDENTITY_DIRECTORY:join(base,'identities')}});
  }
  const a=make('one','z-source','a-data'),b=make('two','a-source','z-data');
  assert.notEqual(a.inputHashes[0].role,b.inputHashes[0].role);assert.deepEqual(a.identity,b.identity);assert.equal(a.checkId,b.checkId);
 }finally{rmSync(temp,{recursive:true,force:true});}
});
