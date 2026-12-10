// CI controls for handwritten Lean/synthetic nominal metadata, not Rust extraction.
import assert from 'node:assert/strict';
import {execFileSync,spawnSync} from 'node:child_process';
import {mkdirSync,existsSync,readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {requireLeanSuccess,requireAeneasExporterRejection} from './lean_rejection.mjs';
export const productAliasCases=[
 {name:'good_unit',sources:['good_unit']},
 {name:'ordinary_product',sources:['ordinary_product','ordinary_private']},
 {name:'bad_word'}, {name:'bad_flag'}, {name:'bad_product'},
];
function captureProcess(directory,label,result){
 writeFileSync(join(directory,label+'.stdout'),result.stdout??'');
 writeFileSync(join(directory,label+'.stderr'),result.stderr??'');
 writeFileSync(join(directory,label+'.status.json'),JSON.stringify({status:result.status,signal:result.signal,error:result.error?.message??null},null,2)+'\n');
}
export function checkProductAliases(stage,root,parent,env){
 const out=join(parent,'registered-aliases'),fixture=join(root,'tools/fixtures/product-alias-guard');
 mkdirSync(out,{recursive:true});
 const paths=productAliasCases.map(row=>({...row,directory:join(out,row.name),doc:join(out,row.name,'unit.json'),certificate:join(out,row.name,'Artifact.lean')}));
 const compiled=join(out,'ProductAliasGuard.olean');
 // Check the entire output set before any process; stale sentinels must survive.
 assert.equal(existsSync(compiled),false,'Alias module must not preexist');
 for(const row of paths){assert.equal(existsSync(row.doc),false,'Alias JSON must not preexist');assert.equal(existsSync(row.certificate),false,'Alias certificate must not preexist');}
 const aliasEnv={...env,LEAN_PATH:out+':'+stage+':'+env.LEAN_PATH};
 const options={cwd:root,env:aliasEnv,encoding:'utf8'};
 const flags=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];
 const ready="'ProductAliasGuard.fixture_ready' does not depend on any axioms";
 const compiledResult=spawnSync('lean',[...flags,'--root='+fixture,'-o',compiled,join(fixture,'ProductAliasGuard.lean')],options);
 captureProcess(out,'module',compiledResult);
 process.stdout.write(requireLeanSuccess(compiledResult,'Handwritten alias fixture module',ready));
 assert.equal(existsSync(compiled),true,'Alias module output missing');
 const report=[];
 for(const row of paths){
  mkdirSync(row.directory,{recursive:true});
  assert.equal(existsSync(row.doc),false);assert.equal(existsSync(row.certificate),false);
  const args=['-DwarningAsError=true','--run',join(root,'proof/ExportAeneasScalar.lean'),'ProductAliasGuard','ProductAliasGuard.'+row.name,row.doc,row.certificate,'unit.json','--closed-calls','--nominal-types',join(fixture,'translation.json'),join(fixture,'source.llbc.json')];
  if(!row.sources){
   const result=spawnSync('lean',args,options);
   captureProcess(row.directory,'export',result);
   requireAeneasExporterRejection(result,'Registered alias '+row.name,{kind:'nominal-unit-alias'});
   assert.equal(existsSync(row.doc),false,'Refused alias JSON exists');assert.equal(existsSync(row.certificate),false,'Refused alias certificate exists');
   report.push({root:row.name,status:'exact-refusal-no-outputs'});continue;
  }
  // This untrusted exporter produces no proof-completion claim. Both generated
  // files and a separate kernel invocation with the complete inventory follow.
  execFileSync('lean',args,{...options,stdio:'inherit'});
  assert.equal(existsSync(row.doc),true);assert.equal(existsSync(row.certificate),true);
  const document=JSON.parse(readFileSync(row.doc,'utf8'));
  assert.deepEqual(document.functions.map(f=>f.name),row.sources.map(name=>'ProductAliasGuard.'+name),'Exact alias dependency inventory');
  const completion="'AeneasCallsArtifact.json_matches' depends on axioms:";
  const result=spawnSync('lean',[...flags,row.certificate],options);
  captureProcess(row.directory,'kernel',result);
  const stdout=requireLeanSuccess(result,'Handwritten alias positive '+row.name,completion);
  for(const kind of ['callee_eq','source_eq'])for(let i=0;i<row.sources.length;i++)assert.equal(result.stdout.split("'AeneasCallsArtifact."+kind+i+"' depends on axioms:").length,2,'Alias claim completion '+kind+i);
  assert.equal([...result.stdout.matchAll(/'AeneasCallsArtifact\.(?:callee_eq|source_eq)\d+' depends on axioms:/g)].length,row.sources.length*2,'Unexpected alias claim ledger');
  assert.equal(result.stdout.split(completion).length,2);
  process.stdout.write(stdout);report.push({root:row.name,status:'complete-positive',definitions:row.sources.length,claims:row.sources.length*2+1});
 }
 writeFileSync(join(out,'checks.json'),JSON.stringify({scope:'handwritten Lean with synthetic nominal metadata; not Rust extraction',cases:report},null,2)+'\n');
 console.log('Two handwritten registered-Unit/unregistered-product positives and three exact registered-alias refusals passed.');
}
