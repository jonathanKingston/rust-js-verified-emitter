import assert from'node:assert/strict';import{test}from'node:test';
import{requireEnumCompletion,requireEnumRefusal}from'./aeneas_enum_checks.mjs';
// Synthetic accounting fixtures; these strings are not kernel proof evidence.
const doc={enums:[{name:'Source.Filter',discriminants:[1,9,42]}],functions:[{}]};
const names=['enum_observe0_0','enum_observe0_1','enum_observe0_2','callee_eq0','source_eq0'];
const cert=names.map(n=>'theorem '+n+' : True := by trivial\n#print axioms '+n+'\n').join('')+'theorem json_matches : True := by trivial\n#print axioms AeneasCallsArtifact.json_matches\n';
const stdout=names.map(n=>"'AeneasCallsArtifact."+n+"' depends on axioms: [propext]\n").join('')+"'AeneasCallsArtifact.json_matches' depends on axioms: [propext]\n";
const result={status:0,signal:null,stdout,stderr:''};
test('enum whole completion derives all expected facts from explicit tag layouts',()=>{requireEnumCompletion(result,cert,doc);});
test('missing extra duplicate and moved observation evidence fails closed',()=>{
 for(const changed of [cert.replace('theorem enum_observe0_1 : True := by trivial\n#print axioms enum_observe0_1\n',''),cert+'theorem enum_observe1_0 : True := by trivial\n#print axioms enum_observe1_0\n',cert.replace('#print axioms enum_observe0_0\n','set_option maxRecDepth 999\n#print axioms enum_observe0_0\n')])assert.throws(()=>requireEnumCompletion(result,changed,doc));
 for(const changed of [stdout.replace("'AeneasCallsArtifact.enum_observe0_1' depends on axioms: [propext]\n",''),stdout+"'AeneasCallsArtifact.enum_observe0_0' depends on axioms: [propext]\n"])assert.throws(()=>requireEnumCompletion({...result,stdout:changed},cert,doc));
});
test('tag corruption process errors quiet0 resource failures and sorry never count',()=>{
 for(const tags of [[],[1,1],[1,-1],[4294967296],[0.5]])assert.throws(()=>requireEnumCompletion(result,cert,{...doc,enums:[{name:'Source.Filter',discriminants:tags}]}));
 for(const patch of [{status:1},{signal:'SIGABRT'},{error:new Error('spawn')},{stdout:''},{stderr:'memory_exception: excessive memory'},{stdout:stdout+'sorryAx'}])assert.throws(()=>requireEnumCompletion({...result,...patch},cert,doc));
});
test('byte-only mode retains every constructor observation while excluding source claims explicitly',()=>{
 const source='theorem source_eq0 : True := by trivial\n#print axioms source_eq0\n',line="'AeneasCallsArtifact.source_eq0' depends on axioms: [propext]\n";
 requireEnumCompletion({...result,stdout:stdout.replace(line,'')},cert.replace(source,''),doc,'bytes','callee-only');
 assert.throws(()=>requireEnumCompletion({...result,stdout:stdout.replace(line,'')},cert.replace(source,''),doc));
});

import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {requireAeneasExporterRejection,requireLeanRejection} from './lean_rejection.mjs';
const priorCapture=fs.readFileSync(new URL('./fixtures/aeneas-enum-refusals-private-decoders.json',import.meta.url));
const captured=JSON.parse(priorCapture);
const signed=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-fields-enum-replay.json',import.meta.url)));
test('actual enum admission captures bind their exact fixture and exporter',()=>{
 const hash=p=>createHash('sha256').update(fs.readFileSync(p)).digest('hex');
 assert.equal(signed.previousSha256,'d45cd0ceaac7765a87e6daaac09ba694f240bb69ca7f7a19ec8cb57ea8075a76');
 assert.equal(createHash('sha256').update(priorCapture).digest('hex'),signed.previousSha256);
 const single=JSON.parse(fs.readFileSync(new URL('./fixtures/single-proof-enum-replay.json',import.meta.url)));
 assert.equal(single.previousSha256,'7b9a1b647d8a896c67dfeffdc1240ed73a8be618590f7d96cab787411ab85723');
 assert.equal(hash(new URL('./fixtures/signed-fields-enum-replay.json',import.meta.url)),single.previousSha256);
 const text=JSON.parse(fs.readFileSync(new URL('./fixtures/text-values-enum-replay.json',import.meta.url)));
 assert.equal(text.previousSha256,'024e0f6f4488a3104e02feb40b05020c7c56eedf92c0cda97e73c0ad7f9bbac7');
 assert.equal(hash(new URL('./fixtures/single-proof-enum-replay.json',import.meta.url)),text.previousSha256);
 const live=JSON.parse(fs.readFileSync(new URL('./fixtures/live-index-enum-replay.json',import.meta.url)));
 assert.equal(live.previousSha256,'58acfdabe87e6435063fdbc1e235390a92d86c90f49c1d55fc7bef9744405136');
 assert.equal(hash(new URL('./fixtures/text-values-enum-replay.json',import.meta.url)),live.previousSha256);
 const literal=JSON.parse(fs.readFileSync(new URL('./fixtures/literal-index-enum-replay.json',import.meta.url)));
 assert.equal(literal.previousSha256,'d18ff6231bad7b9852a44bbbc351bf727cf56b25d2f9897580bd9a33a31f017e');
 assert.equal(hash(new URL('./fixtures/live-index-enum-replay.json',import.meta.url)),literal.previousSha256);
 const updates=JSON.parse(fs.readFileSync(new URL('./fixtures/update-vector-enum-replay.json',import.meta.url)));
 assert.equal(updates.previousSha256,'dd498c62815abd9d4c580359ae25d50c11f4f66881400211b9e588e845480964');
 assert.equal(hash(new URL('./fixtures/literal-index-enum-replay.json',import.meta.url)),updates.previousSha256);
 const fixed=JSON.parse(fs.readFileSync(new URL('./fixtures/fixed-array-enum-replay.json',import.meta.url)));
 assert.equal(fixed.previousSha256,'1899f5efee31de13d80394f29fa45017fdf9c4cf748cc4e4c28b5ec040b23c01');
 assert.equal(hash(new URL('./fixtures/update-vector-enum-replay.json',import.meta.url)),fixed.previousSha256);
 const vectors=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-vector-enum-replay.json',import.meta.url)));
 assert.equal(vectors.previousSha256,'d73c633ba38af53b1e0aedab6ec981dd1f9c2505834deb6a978cf03e5c7235d7');
 assert.equal(hash(new URL('./fixtures/fixed-array-enum-replay.json',import.meta.url)),vectors.previousSha256);
 const casts=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-cast-enum-replay.json',import.meta.url)));
 assert.equal(casts.previousSha256,'fcd03657f50cba734dfa96f8a22d5eb9eb2a5972a5cc6b35ccecbce874891637');
 assert.equal(hash(new URL('./fixtures/signed-vector-enum-replay.json',import.meta.url)),casts.previousSha256);
 const choices=JSON.parse(fs.readFileSync(new URL('./fixtures/option-values-enum-replay.json',import.meta.url)));
 assert.equal(choices.previousSha256,'8e8f36c89386477cbd29469a7375ae98cf5d2d8eedfb3ebeb1ef0097533eac9c');
 assert.equal(hash(new URL('./fixtures/signed-cast-enum-replay.json',import.meta.url)),choices.previousSha256);
 const stores=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-store-enum-replay.json',import.meta.url)));
 assert.equal(stores.previousSha256,'56fc902bfb7c3db6c6b9e940b21d7156171650640fc0503e6ef62af4fdfb06ef');
 assert.equal(hash(new URL('./fixtures/option-values-enum-replay.json',import.meta.url)),stores.previousSha256);
 const textStore=JSON.parse(fs.readFileSync(new URL('./fixtures/text-store-enum-replay.json',import.meta.url)));
 assert.equal(textStore.previousSha256,'561fbbcdee54f39ecaf3e699a729bfa8a8f186d9d9703270d650ade3bd809cbd');
 assert.equal(hash(new URL('./fixtures/signed-store-enum-replay.json',import.meta.url)),textStore.previousSha256);
 const livePairs=JSON.parse(fs.readFileSync(new URL('./fixtures/live-pair-enum-replay.json',import.meta.url)));
 assert.equal(livePairs.previousSha256,'acb51a43f6b97258b25bf12fe9d1038bbcf595d4fa3bf98ca9c843e96d70c9a6');
 assert.equal(hash(new URL('./fixtures/text-store-enum-replay.json',import.meta.url)),livePairs.previousSha256);
 const newFieldsProof=JSON.parse(fs.readFileSync(new URL('./fixtures/option-field-enum-replay.json',import.meta.url)));
 assert.equal(newFieldsProof.previousSha256,'63ee74004bd575ca1b4396ebdd4fa428ef671358eb8e0e2d92d82e6417e7573a');
 assert.equal(hash(new URL('./fixtures/live-pair-enum-replay.json',import.meta.url)),newFieldsProof.previousSha256);
 const optionalVectorProof=JSON.parse(fs.readFileSync(new URL('./fixtures/optional-vector-enum-replay.json',import.meta.url)));
 assert.equal(optionalVectorProof.previousSha256,'853358719f956a0795745dcd372e77beeaf3e38db77dcb0f34d447998df9a18b');
 assert.equal(hash(new URL('./fixtures/option-field-enum-replay.json',import.meta.url)),optionalVectorProof.previousSha256);
 const resultProof=JSON.parse(fs.readFileSync(new URL('./fixtures/option-results-enum-replay.json',import.meta.url)));
 assert.equal(resultProof.previousSha256,'a63807b13610a17f23470ac78a55c0432c61f92a7ad927317f993eca60f20ffa');
 assert.equal(hash(new URL('./fixtures/optional-vector-enum-replay.json',import.meta.url)),resultProof.previousSha256);
 const inputProof=JSON.parse(fs.readFileSync(new URL('./fixtures/result-inputs-enum-replay.json',import.meta.url)));
 assert.equal(inputProof.previousSha256,'5c69cd9720e785aa8fb92f264d4e8aca7450415f20788bf3ad03eb3e3ee90911');
 assert.equal(hash(new URL('./fixtures/option-results-enum-replay.json',import.meta.url)),inputProof.previousSha256);
 const signedResultProof=JSON.parse(fs.readFileSync(new URL('./fixtures/signed-results-enum-replay.json',import.meta.url)));
 assert.equal(signedResultProof.previousSha256,'ca5429c779ce954e769f1e87ca62e366a9e4dbcba484923f6069418e2a199a33');
 assert.equal(hash(new URL('./fixtures/result-inputs-enum-replay.json',import.meta.url)),signedResultProof.previousSha256);
 const recordResultProof=JSON.parse(fs.readFileSync(new URL('./fixtures/result-records-enum-replay.json',import.meta.url)));
 assert.equal(recordResultProof.previousSha256,'9166d2a010bfdd1f7aead32236a77d11274a0c947e51a5715b573de2b5cf842b');
 assert.equal(hash(new URL('./fixtures/signed-results-enum-replay.json',import.meta.url)),recordResultProof.previousSha256);
 assert.equal(hash(new URL('../proof/ExportAeneasScalar.lean',import.meta.url)),recordResultProof.exporterSha256);
 assert.equal(recordResultProof.generatedSourceSha256,signedResultProof.generatedSourceSha256);
 assert.deepEqual(recordResultProof.cases,signedResultProof.cases);
 assert.equal(signedResultProof.generatedSourceSha256,inputProof.generatedSourceSha256);
 assert.deepEqual(signedResultProof.cases,inputProof.cases);
 assert.equal(inputProof.generatedSourceSha256,resultProof.generatedSourceSha256);
 assert.deepEqual(inputProof.cases,resultProof.cases);
 assert.equal(resultProof.generatedSourceSha256,optionalVectorProof.generatedSourceSha256);
 assert.deepEqual(resultProof.cases,optionalVectorProof.cases);
 assert.equal(optionalVectorProof.generatedSourceSha256,newFieldsProof.generatedSourceSha256);
 assert.deepEqual(optionalVectorProof.cases,newFieldsProof.cases);
 assert.equal(newFieldsProof.generatedSourceSha256,livePairs.generatedSourceSha256);
 assert.deepEqual(newFieldsProof.cases,livePairs.cases);
 assert.equal(livePairs.generatedSourceSha256,textStore.generatedSourceSha256);
 assert.deepEqual(livePairs.cases,textStore.cases);
 assert.equal(textStore.generatedSourceSha256,stores.generatedSourceSha256);
 assert.deepEqual(textStore.cases,stores.cases);
 assert.equal(stores.generatedSourceSha256,choices.generatedSourceSha256);
 assert.deepEqual(stores.cases,choices.cases);
 assert.equal(choices.generatedSourceSha256,casts.generatedSourceSha256);
 assert.deepEqual(choices.cases,casts.cases);
 assert.equal(casts.generatedSourceSha256,vectors.generatedSourceSha256);
 assert.deepEqual(casts.cases,vectors.cases);
 assert.equal(vectors.generatedSourceSha256,fixed.generatedSourceSha256);
 assert.deepEqual(vectors.cases,fixed.cases);
 assert.equal(fixed.generatedSourceSha256,updates.generatedSourceSha256);
 assert.deepEqual(fixed.cases,updates.cases);
 assert.equal(updates.generatedSourceSha256,literal.generatedSourceSha256);
 assert.deepEqual(updates.cases,literal.cases);
 assert.equal(literal.generatedSourceSha256,live.generatedSourceSha256);
 assert.deepEqual(literal.cases,live.cases);
 assert.equal(live.generatedSourceSha256,text.generatedSourceSha256);
 assert.deepEqual(live.cases,text.cases);
 assert.equal(text.generatedSourceSha256,single.generatedSourceSha256);
 assert.deepEqual(text.cases,single.cases);
 assert.equal(single.generatedSourceSha256,signed.generatedSourceSha256);
 assert.deepEqual(single.cases,signed.cases);
 assert.equal(signed.generatedSourceSha256,captured.loadedReplay.generatedSourceSha256);
 assert.deepEqual(signed.cases,captured.loadedReplay.cases);
 assert.equal(hash(new URL('./fixtures/aeneas-enum-constructor.rs',import.meta.url)),captured.fixtureSha256);
 const original=JSON.parse(fs.readFileSync(new URL('./fixtures/aeneas-enum-refusals.json',import.meta.url)));
 assert.equal(captured.loadedReplay.generatedSourceSha256,original.generatedSourceSha256);
 assert.deepEqual(Object.keys(captured.loadedReplay.cases),Object.keys(captured.cases));
 for(const [label,row]of Object.entries(captured.cases)){
  requireAeneasExporterRejection(row,label,row.reason);
  const loaded=captured.loadedReplay.cases[label];
  const diagnostic=requireLeanRejection(loaded,label);
  assert.equal(loaded.stderr,'');
  assert.equal(diagnostic,loaded.driver+':4:0: error: '+row.stderr.replace(/^uncaught exception: /,''));
 }
});
test('enum refusal class excludes other diagnostics, process faults and unknown policies',()=>{
 for(const [label,row]of Object.entries(captured.cases)){
  for(const patch of[{status:0},{status:2},{status:137},{signal:'SIGABRT'},{error:new Error('spawn')},{stderr:'uncaught exception: other failure\n'},{stderr:row.stderr+'error: proof failed\n'},{stdout:'sorryAx'},{stdout:'memory_exception'},{stdout:'internal Lean error'},{stderr:row.stderr+'maximum recursion depth reached\n'}])assert.throws(()=>requireAeneasExporterRejection({...row,...patch},label,row.reason));
  for(const reason of[{kind:'functional-enum',reason:'unknown'},{...row.reason,extra:1}])assert.throws(()=>requireAeneasExporterRejection(row,label,reason));
 }
});

import os from 'node:os';
import path from 'node:path';
test('enum operational refusals require fresh paired outputs before and after',()=>{
 const dir=fs.mkdtempSync(path.join(os.tmpdir(),'enum-refusal-'));try{
  const files=[dir+'/unit.json',dir+'/Artifact.lean'],row=captured.cases.record_parameter;
  requireEnumRefusal('record_parameter','parameters',files,()=>row);
  fs.writeFileSync(files[0],'stale');assert.throws(()=>requireEnumRefusal('record_parameter','parameters',files,()=>row));fs.unlinkSync(files[0]);
  assert.throws(()=>requireEnumRefusal('record_parameter','parameters',files,()=>{fs.writeFileSync(files[1],'unexpected');return row;}));
 }finally{fs.rmSync(dir,{recursive:true,force:true});}
});
