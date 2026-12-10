// Source-spec/metadata regressions only: no real Lean/Cargo/Charon/browser jobs.
import{test}from'node:test';import assert from'node:assert/strict';import fs from'node:fs';import{tmpdir}from'node:os';import{join,dirname,resolve}from'node:path';import{fileURLToPath}from'node:url';import{execFileSync}from'node:child_process';import{createHash}from'node:crypto';
import{measuredRevision,unsignedRevision,sourceSpec}from'./source-specs.mjs';import{splitBuild}from'./prepare.mjs';import{normalizeDerivedReport,isDerivedReport}from'./derived-reports.mjs';import{classifyFailure}from'./runtime-outcomes.mjs';
const root=resolve(process.env.PROOF_WORKERS_TEST_SOURCE??resolve(dirname(fileURLToPath(import.meta.url)),'../..')),sha=b=>createHash('sha256').update(b).digest('hex'),reportPath='target/browser-fixtures/aeneas-unsigned/report.json';
function fixture(prefix,{payload=false,semantic='same'}={}){
 const files={'Artifact.lean':Buffer.from('def proof := 1\n'),'Unsigned.lean':Buffer.from(`/-- Source: '${prefix}/source/fixture.rs', lines 1:0-2:0 -/\ndef payload := "${semantic}"\n`),'Unsigned.llbc':Buffer.from(JSON.stringify({charon_version:'0.1',translated:{files:[{name:{Local:prefix+'/source/fixture.rs'}}]},semantic:'same'})),'unit.json':Buffer.from('{"body":["byte_literal",255]}')};
 const data={source:'actual fresh host Rust extraction',pointerWidthsAdmitted:false,coreProfile:'fixed-width',sourceFunctions:13,positiveByteCertificates:2,syntacticByteMutationRejections:1,coherentSourceForgeriesRejected:1,admissionRefusals:3,nativeCoreOxcCases:707,proofArgs:['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'],certificatesOnly:false,files:Object.fromEntries(Object.entries(files).map(([name,b])=>[name,{bytes:b.length,sha256:sha(b)}]))};
 const bytes=Buffer.from(JSON.stringify(data,null,2));return{files,data,bytes,normalize:(raw=bytes)=>normalizeDerivedReport({path:reportPath,revision:unsignedRevision,bytes:raw,prefixes:[[prefix+'/source','%SOURCE%']],lookup:path=>{const name=path.split('/').at(-1);return{bytes:files[name],role:payload&&name==='Unsigned.lean'?'include-payload':'raw'};}})};
}
test('exact approved unsigned build adds all nine suites and both model checks',()=>{
 const build=execFileSync('git',['show',unsignedRevision+':tools/build.sh'],{cwd:root,encoding:'utf8'}),spec=sourceSpec(unsignedRevision,sha(build)),parts=splitBuild(build);
 assert.equal(parts.suites.length,9);assert.equal(spec.suites.length,9);assert(parts.suites.some(s=>s.id==='unsigned'));
 assert(parts.prepared.includes('proof/LlbcUnsigned.lean'));assert(parts.body.includes('proof/AeneasUnsigned.lean'));
 for(const suite of parts.suites)assert.equal(build.split(suite.line).length,2);
 for(const value of['wrong','',null])assert.throws(()=>sourceSpec(unsignedRevision,value));for(const name of['main','__proto__','constructor','toString'])assert.throws(()=>sourceSpec(name));assert.throws(()=>splitBuild(build.replace('aeneas_unsigned.mjs','different.mjs')));
 assert.equal(sourceSpec(measuredRevision).suites.length,8);
});
test('raw-bound audit digests permit only derived provenance differences',()=>{
 const a=fixture('/run/a'),b=fixture('/longer/run/b'),na=a.normalize(),nb=b.normalize();assert.equal(na.bytes.toString(),nb.bytes.toString());assert(na.edits.length>0);assert.equal(na.bindings.length,4);assert(na.edits.every(e=>e.source.rawSha256&&e.pointer.startsWith('/files/')));
});
test('derived report rejects wrong raw hashes, lengths, duplicate keys and unapproved schema/path/revision',()=>{
 const f=fixture('/run/a'),hashWrong=structuredClone(f.data);hashWrong.files['Unsigned.llbc'].sha256='0'.repeat(64);assert.throws(()=>f.normalize(Buffer.from(JSON.stringify(hashWrong))),/bind raw/);
 const lengthWrong=structuredClone(f.data);lengthWrong.files['Unsigned.lean'].bytes++;assert.throws(()=>f.normalize(Buffer.from(JSON.stringify(lengthWrong))),/bind raw/);
 assert.throws(()=>f.normalize(Buffer.from(f.bytes.toString().replace('"sourceFunctions": 13','"sourceFunctions": 13, "sourceFunctions": 13'))),/Duplicate/);
 assert.equal(isDerivedReport(reportPath,measuredRevision),false);assert.equal(isDerivedReport('other/report.json',unsignedRevision),false);
 assert.throws(()=>normalizeDerivedReport({path:'other/report.json',revision:unsignedRevision,bytes:f.bytes}),/Unreviewed/);
 const extra=structuredClone(f.data);extra.files['other.json']={bytes:0,sha256:sha(Buffer.alloc(0))};assert.throws(()=>f.normalize(Buffer.from(JSON.stringify(extra))),/schema/);
});
test('derived digest handling never normalizes semantic literals or include payloads',()=>{
 const a=fixture('/run/a',{semantic:'/run/a/source/observable'}),b=fixture('/run/b',{semantic:'/run/b/source/observable'});assert.notEqual(a.normalize().bytes.toString(),b.normalize().bytes.toString());
 const pa=fixture('/run/a',{payload:true}),pb=fixture('/run/b',{payload:true});assert.notEqual(pa.normalize().bytes.toString(),pb.normalize().bytes.toString());
 const f=fixture('/run/a'),changed=structuredClone(f.data);changed.coreProfile='/run/a/source/observable';const n=f.normalize(Buffer.from(JSON.stringify(changed)));assert(n.bytes.toString().includes('/run/a/source/observable'));
});
test('unsigned runtime refusals are exact case/diagnostic bound and fatal failures override',()=>{
 const rec=selected=>({status:1,argv:['--run','RunAeneasScalar.lean','Unsigned',selected],identity:{role:'runtime',namespace:'aeneas_unsigned.mjs'}});
 assert.equal(classifyFailure(rec('UnsignedSource.unsupported_add'),'uncaught exception: checked arithmetic is currently limited to u32',false),'admission/unsigned-unsupported-arithmetic');
 for(const[selected,type]of[['UnsignedSource.unsupported_usize','Usize'],['UnsignedSource.unsupported_signed','I32']])assert.equal(classifyFailure(rec(selected),'uncaught exception: unsupported or erased nominal functional type: Aeneas.Std.'+type,false),'admission/unsigned-unsupported-type');
 assert.equal(classifyFailure(rec('UnsignedSource.other'),'unsupported functional type',false),null);assert.equal(classifyFailure(rec('UnsignedSource.unsupported_add'),'unsupported functional type',false),null);assert.equal(classifyFailure(rec('UnsignedSource.unsupported_add'),'checked arithmetic requires u32; error: internal exception',true),null);
});

test('source inventory is pinned independently and its specifications are immutable',()=>{
 for(const revision of[measuredRevision,unsignedRevision]){const spec=sourceSpec(revision);assert.equal(Object.values(spec.expectedNamespaces).reduce((a,b)=>a+b,0),spec.expectedLeanInvocations);assert(Object.isFrozen(spec.suites));assert(Object.isFrozen(spec.suites[0]));assert(Object.isFrozen(spec.expectedNamespaces));}
 assert.equal(sourceSpec(unsignedRevision).expectedNamespaces.build,49);assert.equal(sourceSpec(unsignedRevision).expectedNamespaces['aeneas_unsigned.mjs'],9);
});

test('artifact comparison validates derived raw bindings even when reports are byte-identical',async()=>{
 const {compareRuns}=await import('./compare.mjs');const temp=fs.mkdtempSync(join(tmpdir(),'derived-artifact-dummy-'));try{
  function report(f,prefix,kind){const artifacts=[];for(const[name,bytes]of Object.entries({...f.files,'report.json':f.bytes})){const blob=join(temp,sha(bytes));if(!fs.existsSync(blob))fs.writeFileSync(blob,bytes);artifacts.push({path:'target/browser-fixtures/aeneas-unsigned/'+name,rawSha256:sha(bytes),rawBlob:blob,role:'raw'});}artifacts.sort((a,b)=>a.path.localeCompare(b.path));return{manifest:{baseline:unsignedRevision,kind,sourceTreeHash:'same',buildHash:'same',toolingHashes:[],preparedImportIdentity:'same',requiredSuiteFamilies:[]},result:{valid:true,completed:[],invocations:[{checkId:'same',identity:{},complete:true,status:0}]},prefixes:[[prefix+'/source','%SOURCE%']],buildArtifacts:artifacts};}
  const a=fixture('/run/a'),b=fixture('/longer/run/b');assert.equal(compareRuns(report(a,'/run/a','original-serial-build-candidate'),report(b,'/longer/run/b','complete-pooled-build-candidate')).equivalent,true);
  const bad=fixture('/run/a');bad.data.files['Unsigned.llbc'].sha256='0'.repeat(64);bad.bytes=Buffer.from(JSON.stringify(bad.data));const reference=report(bad,'/run/a','original-serial-build-candidate'),candidate=report(bad,'/run/a','complete-pooled-build-candidate');const comparison=compareRuns(reference,candidate);assert.equal(comparison.equivalent,false);assert(comparison.errors.some(e=>e.includes('bind raw')));
  const badLength=fixture('/run/a');badLength.data.files['Unsigned.lean'].bytes++;badLength.bytes=Buffer.from(JSON.stringify(badLength.data));assert.equal(compareRuns(report(badLength,'/run/a','original-serial-build-candidate'),report(badLength,'/run/a','complete-pooled-build-candidate')).equivalent,false);
  const mutant=fixture('/run/a');mutant.files['Artifact.lean']=Buffer.from('def proof := 2\n');mutant.data.files['Artifact.lean']={bytes:mutant.files['Artifact.lean'].length,sha256:sha(mutant.files['Artifact.lean'])};mutant.bytes=Buffer.from(JSON.stringify(mutant.data,null,2));assert.equal(compareRuns(report(a,'/run/a','original-serial-build-candidate'),report(mutant,'/run/a','complete-pooled-build-candidate')).equivalent,false);
  const whitespace=fixture('/run/a');whitespace.bytes=Buffer.from(JSON.stringify(whitespace.data));assert.equal(compareRuns(report(a,'/run/a','original-serial-build-candidate'),report(whitespace,'/run/a','complete-pooled-build-candidate')).equivalent,false);
 }finally{fs.rmSync(temp,{recursive:true,force:true});}
});
test('independent namespace census rejects a completed manifest that omitted its checks',async()=>{
 const{runPool}=await import('./pool.mjs');const temp=fs.mkdtempSync(join(tmpdir(),'namespace-inventory-dummy-'));try{
 const result=await runPool({version:1,expectedNamespaceCounts:{build:1},tasks:[{id:'omission',argv:[process.execPath,'-e','process.exit(0)'],cwd:temp,deps:[],locks:[]}]},{directory:join(temp,'run'),sampleMs:20});assert.equal(result.valid,false);assert.match(result.invalidReason,/independent source namespace inventory/);
 }finally{fs.rmSync(temp,{recursive:true,force:true});}
});
