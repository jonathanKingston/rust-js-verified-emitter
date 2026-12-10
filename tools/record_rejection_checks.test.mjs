import {requireClosedCompletion} from './aeneas_completion.mjs';
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {mkdtempSync,writeFileSync,readFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {mutateCertificate,mutateProgramCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {replaceUnique,writeChanged,requireAbsent} from './record_rejection_checks.mjs';
test('mutation requires exactly one intended pattern and changed text',()=>{
 assert.equal(replaceUnique('before target after','target','changed','control'),'before changed after');
 for(const text of ['missing','target target'])assert.throws(()=>replaceUnique(text,'target','changed','control'));
 assert.throws(()=>replaceUnique('target','target','target','control'));
 assert.throws(()=>replaceUnique('target','','changed','control'));
});
test('mutation must change actual bytes and reject stale input or noop writer',()=>{
 const dir=mkdtempSync(join(tmpdir(),'record-mutation-'));const p=join(dir,'artifact');
 try{
  writeFileSync(p,'original');writeChanged(p,'original','changed','control');assert.equal(readFileSync(p,'utf8'),'changed');
  assert.throws(()=>writeChanged(p,'original','new','stale'));
  writeFileSync(p,'original');assert.throws(()=>writeChanged(p,'original','changed','noop',()=>{}));
 }finally{rmSync(dir,{recursive:true,force:true})}
});
test('each stale paired artifact refuses before a process can run',()=>{
 const dir=mkdtempSync(join(tmpdir(),'record-absence-'));const paths=[join(dir,'module.mjs'),join(dir,'module.d.mts')];
 try{requireAbsent(paths,'control');for(const p of paths){writeFileSync(p,'stale');assert.throws(()=>requireAbsent(paths,'control'));rmSync(p)}}
 finally{rmSync(dir,{recursive:true,force:true})}
});
test('actual record harness mutation block selects unique full projections',()=>{
 const source=readFileSync(new URL('./aeneas_records.mjs',import.meta.url),'utf8');
 const body=source.slice(source.indexOf(' const changedLabels='),source.indexOf('\n}finally'));
 const execute=new Function('originalJSON','originalCert','doc','cert','replaceUnique','writeChanged','writeFileSync','rejectedLean','mutateCertificate','withoutSourceProofs','spawnSync','proofArgs','assert','leanEnv','root','requireClosedCompletion',body);
 const dir=mkdtempSync(join(tmpdir(),'record-harness-'));const doc=join(dir,'unit.json'),cert=join(dir,'Artifact.lean');
 const originalJSON='{"functions":[{}],"records":[{"name":"count"}],"body":["field",1,0,["local",0]]}';const chars=text=>'(String.ofList ['+[...text].map(c=>'Char.ofNat '+c.codePointAt(0)).join(',')+'])';const originalCert='theorem callee_eq0 : True := by trivial\n#print axioms callee_eq0\ndef program0 : Tree := (.ret (.field 1 0 (.local 0)))\ntheorem source_eq0 : True := by trivial\n#print axioms source_eq0\ntheorem bytes_chunk0 : encodeExpr (.field 1 0 (.local 0)) = '+chars('["field",1,0,["local",0]]')+' := by rfl\n';
 try{
  writeFileSync(doc,originalJSON);writeFileSync(cert,originalCert);const order=[];
  execute(originalJSON,originalCert,doc,cert,replaceUnique,writeChanged,writeFileSync,()=>{order.push('rejection')},mutateCertificate,withoutSourceProofs,()=>{assert(!readFileSync(cert,'utf8').includes('theorem source_eq'));order.push('byte-positive');return {status:0,signal:null,stdout:"'AeneasCallsArtifact.callee_eq0' depends on axioms: []\n'AeneasCallsArtifact.json_matches' depends on axioms: []\n",stderr:''}},[],assert,{},dir,requireClosedCompletion);assert.deepEqual(order,['rejection','byte-positive','rejection']);
  writeFileSync(doc,originalJSON);writeFileSync(cert,originalCert);
  assert.throws(()=>execute(originalJSON,originalCert,doc,cert,replaceUnique,writeChanged,writeFileSync,()=>{},mutateCertificate,withoutSourceProofs,()=>({status:0,signal:null,stdout:'out of memory',stderr:''}),[],assert,{},dir,requireClosedCompletion));
  for(const text of [originalJSON.replace('"name":"count"','"name":"missing"'),originalJSON+'"name":"count"']){
   writeFileSync(doc,text);writeFileSync(cert,originalCert);assert.throws(()=>execute(text,originalCert,doc,cert,replaceUnique,writeChanged,writeFileSync,()=>assert.fail('rejection invoked without mutation'),mutateCertificate,withoutSourceProofs,()=>assert.fail('positive invoked without mutation'),[],assert,{},dir,requireClosedCompletion));
  }
 }finally{rmSync(dir,{recursive:true,force:true})}
});
test('actual empty-tag harness scopes a complete function and program definition',()=>{
 const source=readFileSync(new URL('./empty_records.mjs',import.meta.url),'utf8');
 const body=source.slice(source.indexOf(" const entry=data.functions.find"),source.indexOf('\n}finally'));
 const execute=new Function('data','empty','other','originalDoc','originalCert','doc','cert','replaceUnique','writeChanged','spawnSync','env','root','requireKernelFalseClaim','assert','mutateProgramCertificate','withoutSourceProofs','run','proofArgs','requireClosedCompletion',body);
 const dir=mkdtempSync(join(tmpdir(),'empty-harness-'));const doc=join(dir,'unit.json'),cert=join(dir,'Artifact.lean');
 const data={functions:[{name:'EmptySource.empty',parameters:[],result:{record:0},body:['ret',['record',0,[]]]}]};const chars=text=>'(String.ofList ['+[...text].map(c=>'Char.ofNat '+c.codePointAt(0)).join(',')+'])';
 const originalDoc=JSON.stringify(data),originalCert='theorem callee_eq0 : True := by trivial\n#print axioms callee_eq0\ndef program0 : Tree := (.ret (.record 0 []))\ntheorem source_eq0 : True := by trivial\n#print axioms source_eq0\ntheorem bytes_chunk0 : encodeExpr (.record 0 []) = '+chars('["record",0,[]]')+' := by rfl\ntheorem bytes_chunk1 : encode (.ret (.record 0 [])) = '+chars('["ret",["record",0,[]]]')+' := by rfl\ntheorem program_bytes0 : encode program0 = '+chars('["ret",["record",0,[]]]')+' := by simpa only [program0] using bytes_chunk1\n';
 try{
  writeFileSync(doc,originalDoc);writeFileSync(cert,originalCert);let checks=0;
  let positives=0;execute(data,0,1,originalDoc,originalCert,doc,cert,replaceUnique,writeChanged,()=>{if(positives===0){assert(!readFileSync(cert,'utf8').includes('theorem source_eq'));positives++;return {status:0,signal:null,stdout:"'AeneasCallsArtifact.callee_eq0' depends on axioms: []\n'AeneasCallsArtifact.json_matches' depends on axioms: []\n",stderr:''};}return {status:1,signal:null,stdout:'',stderr:'error: type mismatch'}}, {},dir,()=>checks++,assert,mutateProgramCertificate,withoutSourceProofs,()=>assert.fail('old positive helper used'),[],requireClosedCompletion);assert.equal(checks,1);assert.equal(positives,1);
  writeFileSync(doc,originalDoc);writeFileSync(cert,originalCert);
  assert.throws(()=>execute(data,0,1,originalDoc,originalCert,doc,cert,replaceUnique,writeChanged,()=>({status:0,signal:null,stdout:'',stderr:'internal Lean error'}),{},dir,()=>assert.fail('source rejection reached after failed positive'),assert,mutateProgramCertificate,withoutSourceProofs,()=>assert.fail('old positive helper used'),[],requireClosedCompletion));
  writeFileSync(doc,originalDoc);writeFileSync(cert,originalCert);
  assert.throws(()=>execute(data,0,1,originalDoc,originalCert+'\n'+originalCert,doc,cert,replaceUnique,writeChanged,()=>assert.fail('process invoked after ambiguous mutation'),{},dir,()=>{},assert,mutateProgramCertificate,withoutSourceProofs,()=>assert.fail('positive invoked after ambiguous mutation'),[],requireClosedCompletion));
 }finally{rmSync(dir,{recursive:true,force:true})}
});
test('historical exporter receipts retain exact stream hashes and nominal source binding',async()=>{
 const {createHash}=await import('node:crypto');
 const fixture=JSON.parse(readFileSync(new URL('./fixtures/pr40-41-exporter-refusals.json',import.meta.url)));
 const hash=b=>createHash('sha256').update(b).digest('hex');
 assert.equal(fixture.sourceRevision,'850a3d3eb9681aa7de832ca892950929e0070bf0');
 assert.equal(fixture.nominalSourceHash,hash(readFileSync(new URL('./fixtures/pr41-AeneasNominal-original.lean.txt',import.meta.url))));
 assert.equal(fixture.rows.length,15);
 for(const row of fixture.rows){assert.equal(row.status,1);assert.equal(row.signal,null);for(const stream of ['stdout','stderr'])assert.equal(hash(row.streams[stream]),row[stream+'Sha256']);}
});
