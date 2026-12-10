// Functional mocked-process tests only; these are not Lean proof evidence.
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync,mkdtempSync,mkdirSync,existsSync,writeFileSync,rmSync} from 'node:fs';
import {join} from 'node:path';
import {tmpdir} from 'node:os';
import {runInNewContext} from 'node:vm';
import {requireLeanSuccess,requireAeneasExporterRejection} from './lean_rejection.mjs';
const ready="'ProductAliasGuard.fixture_ready' does not depend on any axioms";
const completed="'AeneasCallsArtifact.json_matches' depends on axioms:";
const ok=stdout=>({status:0,signal:null,stdout,stderr:''});
function setup(change={}){
 const parent=mkdtempSync(join(tmpdir(),'product-alias-ci-')),root='/fixture-root',calls=[];
 const source=readFileSync(new URL('./product_alias_checks.mjs',import.meta.url),'utf8').replace(/^import .*;\n/gm,'').replace(/^export /gm,'');
 const output=(path,count)=>{mkdirSync(join(path,'..'),{recursive:true});writeFileSync(path,JSON.stringify({functions:Array.from({length:count},(_,i)=>({name:'ProductAliasGuard.'+(count===1?'good_unit':i===0?'ordinary_product':'ordinary_private')}))}));};
 const context={assert,mkdirSync,existsSync,readFileSync,writeFileSync,join,requireLeanSuccess,requireAeneasExporterRejection,console:{log(){}},process:{stdout:{write(){}}},
  execFileSync(command,args){calls.push(['export-positive',command,args]);const name=args[4].split('.').at(-1);output(args[5],name==='good_unit'?1:2);writeFileSync(args[6],'mock certificate');if(change.document)change.document(args[5]);},
  spawnSync(command,args){calls.push(['spawn',command,args]);if(args.includes('-o')){if(!change.missingModule)writeFileSync(args[args.indexOf('-o')+1],'mock module');return change.compile??ok(ready);}
   if(args.includes('--run')){if(change.refusedOutput)writeFileSync(args[change.refusedOutput==='certificate'?6:5],'unexpected refused output');return change.negative??{status:1,signal:null,stdout:'',stderr:'uncaught exception: nominal metadata does not describe a monomorphic Unit alias\n'};}
   const count=args.at(-1).includes('/good_unit/')?1:2;let stdout='';for(let i=0;i<count;i++)for(const kind of ['callee_eq','source_eq'])stdout+="'AeneasCallsArtifact."+kind+i+"' depends on axioms: [propext]\n";return change.positive??ok(stdout+completed);
  }};
 runInNewContext(source+'\nthis.check=checkProductAliases;',context);
 return{parent,calls,run:()=>context.check('/stage',root,parent,{LEAN_PATH:'/prepared'}),cleanup:()=>rmSync(parent,{recursive:true,force:true})};
}
test('durable alias harness executes all five exact cases and both complete claim inventories',()=>{
 const s=setup();try{s.run();assert.equal(s.calls.filter(c=>c[0]==='export-positive').length,2);assert.equal(s.calls.filter(c=>c[0]==='spawn').length,6);const r=JSON.parse(readFileSync(join(s.parent,'registered-aliases/checks.json'),'utf8'));assert.equal(r.cases.length,5);assert.deepEqual(r.cases.filter(c=>c.status==='complete-positive').map(c=>c.claims),[3,5]);assert.equal(r.cases.filter(c=>c.status==='exact-refusal-no-outputs').length,3);}finally{s.cleanup();}
});
test('any stale alias output prevents every process and preserves each sentinel',()=>{
 for(const name of['good_unit','ordinary_product','bad_word','bad_flag','bad_product'])for(const file of['unit.json','Artifact.lean']){
  const s=setup();try{const dir=join(s.parent,'registered-aliases',name);mkdirSync(dir,{recursive:true});const p=join(dir,file);writeFileSync(p,'sentinel');assert.throws(s.run,/must not preexist/);assert.equal(s.calls.length,0);assert.equal(readFileSync(p,'utf8'),'sentinel');}finally{s.cleanup();}
 }
});
test('fresh fixture module requires completion and its compiled output',()=>{
 for(const change of[{compile:ok('')},{compile:{...ok(''),stderr:ready}},{compile:ok(ready+' sorryAx')},{compile:{...ok(ready),stderr:'out-of-memory'}},{compile:{...ok(ready),status:2}},{missingModule:true}]){
  const s=setup(change);try{assert.throws(s.run);assert.equal(s.calls.length,1);}finally{s.cleanup();}
 }
});
test('positive alias certificates require final stdout completion and every expected claim',()=>{
 for(const positive of[ok(''),{...ok(''),stderr:completed},ok(completed),ok(completed+' sorryAx'),{...ok(completed),signal:'SIGTERM'}]){
  const s=setup({positive});try{assert.throws(s.run);}finally{s.cleanup();}
 }
 const s=setup({document:p=>writeFileSync(p,JSON.stringify({functions:[{name:'ProductAliasGuard.wrong'}]}))});try{assert.throws(s.run,/dependency inventory/);}finally{s.cleanup();}
});
test('negative alias controls exclude resources, extra diagnostics, non1 exits and created output',()=>{
 const good={status:1,signal:null,stdout:'',stderr:'uncaught exception: nominal metadata does not describe a monomorphic Unit alias\n'};
 for(const change of[{status:0},{status:2},{status:124},{status:125},{signal:'SIGABRT'},{error:new Error('spawn')},{stdout:'failed to allocate'},{stdout:'out-of-memory'},{stderr:good.stderr+'uncaught exception: extra\n'}]){
  const s=setup({negative:{...good,...change}});try{assert.throws(s.run);}finally{s.cleanup();}
 }
 for(const which of['json','certificate']){const s=setup({refusedOutput:which});try{assert.throws(s.run,/Refused alias (JSON|certificate) exists/);}finally{s.cleanup();}}
});

test('stale compiled alias module also blocks all processes without overwrite',()=>{
 const s=setup();try{const dir=join(s.parent,'registered-aliases');mkdirSync(dir,{recursive:true});const p=join(dir,'ProductAliasGuard.olean');writeFileSync(p,'sentinel');assert.throws(s.run,/must not preexist/);assert.equal(s.calls.length,0);assert.equal(readFileSync(p,'utf8'),'sentinel');}finally{s.cleanup();}
});
