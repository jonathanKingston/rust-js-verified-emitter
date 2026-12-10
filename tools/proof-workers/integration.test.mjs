// Preparation and identity tests only. No Lean/Cargo/Charon/gate execution.
import {test} from 'node:test';
import {execFileSync} from 'node:child_process';
import assert from 'node:assert/strict';
import {mkdtempSync,mkdirSync,writeFileSync,readFileSync,rmSync,readdirSync,statSync} from 'node:fs';
import {join,dirname,resolve} from 'node:path';
import {tmpdir} from 'node:os';
import {fileURLToPath} from 'node:url';
import {splitBuild,prepare} from './prepare.mjs';
import {sourceSpec} from './source-specs.mjs';
import {verifyPrepared} from './run-prepared.mjs';
import {fingerprint} from './fingerprint-prepared.mjs';
import {invocationIdentity,exactMultiset} from './identities.mjs';
const root=resolve(process.env.PROOF_WORKERS_TEST_SOURCE??resolve(dirname(fileURLToPath(import.meta.url)),'../..'));
const expectedSuites=sourceSpec(execFileSync('git',['rev-parse','HEAD'],{cwd:root,encoding:'utf8'}).trim()).suites.length;

test('build split retains every approved original whole-driver call and common kernel commands',()=>{
 const source=readFileSync(join(root,'tools/build.sh'),'utf8'),split=splitBuild(source);
 assert.equal(split.suites.length,expectedSuites);
 assert(split.body.includes('proof/ExportAeneasScalar.lean'));
 for(const suite of split.suites){assert(source.includes(suite.line));assert(!split.body.includes(suite.line));}
 const originalLean=source.split('\n').filter(line=>/^\s*lean /.test(line));
 const retained=(split.prepared+split.body).split('\n').filter(line=>/^\s*lean /.test(line));
 assert.deepEqual(retained,originalLean);
 assert.throws(()=>splitBuild(source.replace('aeneas_encoding.mjs','changed_driver.mjs')));
});

test('manifest preparation creates isolated complete DAG and fails preflight if adapter changes',()=>{
 const area=mkdtempSync(join(tmpdir(),'proof-prepare-dummy-'));
 try{
  const fake=join(area,'fake');writeFileSync(fake,'dummy executable identity');
  const modules=join(area,'node_modules');mkdirSync(modules);
  const directory=join(area,'run'),imports=join(area,'imports.json');
  writeFileSync(imports,JSON.stringify(fingerprint({toolFiles:[fake],importRoots:[]})));
  const manifest=prepare({source:root,directory,bundle:area,realLean:fake,realLake:fake,nodeModules:modules,preparedImportManifest:imports});
  assert.equal(manifest.tasks.length,expectedSuites+3);assert.equal(manifest.executed,false);assert.equal(manifest.authoritativeFullGate,false);
  assert.deepEqual(manifest.tasks.find(t=>t.id==='loop_export').deps,['common','loop_state']);
  assert.equal(manifest.tasks.find(t=>t.id==='publish').deps.length,expectedSuites);
  for(const name of readdirSync(join(directory,'adapters')))if(name.endsWith('.sh')){assert(statSync(join(directory,'adapters',name)).mode&0o111);execFileSync('/bin/bash',['-n',join(directory,'adapters',name)]);}
  verifyPrepared(manifest,directory);
  writeFileSync(join(directory,'adapters/common.sh'),'changed');
  assert.throws(()=>verifyPrepared(manifest,directory),/Adapter/);
 }finally{rmSync(area,{recursive:true,force:true});}
});

test('original serial adapter preserves inner Lake bridge and one independent build',()=>{
 const area=mkdtempSync(join(tmpdir(),'proof-original-dummy-'));
 try{
  const fake=join(area,'fake');writeFileSync(fake,'dummy executable identity');mkdirSync(join(area,'modules'));
  const directory=join(area,'run'),imports=join(area,'imports.json');
  writeFileSync(imports,JSON.stringify(fingerprint({toolFiles:[fake],importRoots:[]})));
  const manifest=prepare({source:root,directory,bundle:area,realLean:fake,realLake:fake,nodeModules:join(area,'modules'),mode:'original-serial',preparedImportManifest:imports});
  assert.equal(manifest.tasks.length,1);assert(manifest.tasks[0].argv[1].endsWith('outside-lake.sh'));
  const script=readFileSync(join(directory,'adapters/original-build.sh'),'utf8');
  assert(script.includes('"$PROOF_WITH_ENV" bash -c'));
  assert(script.includes('aeneas_loop_state.mjs'));assert(script.includes('test_aeneas_counter_validation.py'));
 }finally{rmSync(area,{recursive:true,force:true});}
});

test('strict identity resolves literal bytes and direct compiled imports and rejects semantic changes',()=>{
 const area=mkdtempSync(join(tmpdir(),'proof-identity-dummy-'));
 try{
  const source=join(area,'Source.lean'),include=join(area,'bytes.txt'),module=join(area,'Foo.olean');
  writeFileSync(include,'exact');writeFileSync(module,'dummy compiled bytes');
  writeFileSync(source,'import Foo\nexample : 1 = 1 := by rfl\ndef bytes := include_str "bytes.txt"\n');
  const env={LEAN_PATH:area,PROOF_IMPORT_ROOTS:'[]',PROOF_RUN_PREFIXES:JSON.stringify([[area,'%RUN%']]),PROOF_PREPARED_IMPORT_IDENTITY:'dummy',PROOF_TRACKED_SOURCE_HASH:'source'};
  const first=invocationIdentity({argv:[source],env,cwd:area,namespace:'test'});
  assert.deepEqual(first.unresolvedImports,[]);assert(first.inputHashes.some(i=>i.path===include));
  assert(first.importHashes.some(i=>i.path===module));
  writeFileSync(include,'changed');const second=invocationIdentity({argv:[source],env,cwd:area,namespace:'test'});assert.notEqual(first.checkId,second.checkId);
  writeFileSync(include,'exact');writeFileSync(source,readFileSync(source,'utf8').replace('1 = 1','2 = 2'));
  const third=invocationIdentity({argv:[source],env,cwd:area,namespace:'test'});assert.notEqual(first.checkId,third.checkId);
  assert.notDeepEqual(exactMultiset([{...first,status:0}]),exactMultiset([{...first,status:0},{...first,status:0}]));
 }finally{rmSync(area,{recursive:true,force:true});}
});

test('comparison requires independent original reference and catches missing checks/artifacts',async()=>{
 const{compareRuns}=await import('./compare.mjs');
 const base={manifest:{kind:'original-serial-build-candidate',sourceTreeHash:'tree',buildHash:'build',toolingHashes:[],preparedImportIdentity:'imports',requiredSuiteFamilies:[]},result:{valid:true,invocations:[{checkId:'a',identity:{source:'exact'},complete:true,status:0}],completed:[]},buildArtifacts:[{path:'dist/a.mjs',rawSha256:'raw',canonicalSha256:'canonical'}]};
 const candidate=JSON.parse(JSON.stringify(base));candidate.manifest.kind='complete-pooled-build-candidate';
 assert.equal(compareRuns(base,candidate).equivalent,true);
 candidate.result.invocations=[];assert.equal(compareRuns(base,candidate).equivalent,false);
 candidate.result.invocations=base.result.invocations;candidate.buildArtifacts=[];assert.equal(compareRuns(base,candidate).equivalent,false);
 assert.equal(compareRuns({...base,manifest:{...base.manifest,kind:'complete-pooled-build-candidate'}},base).equivalent,false);
});
