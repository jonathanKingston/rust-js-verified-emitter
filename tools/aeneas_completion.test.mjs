import {test} from 'node:test';import assert from 'node:assert/strict';
import {requireClosedCompletion} from './aeneas_completion.mjs';
const certificate='theorem callee_eq0 : True := by trivial\n#print axioms callee_eq0\ntheorem source_eq0 : True := by trivial\n#print axioms source_eq0\n';
const stdout="'AeneasCallsArtifact.callee_eq0' does not depend on any axioms\n'AeneasCallsArtifact.source_eq0' depends on axioms: [propext]\n'AeneasCallsArtifact.json_matches' depends on axioms: [propext]\n";
const good={status:0,signal:null,stdout,stderr:''};
test('every declared source/callee claim and final JSON must complete',()=>{
 requireClosedCompletion(good,certificate,'whole',1);
 assert.throws(()=>requireClosedCompletion(good,certificate,'whole',2));
 assert.throws(()=>requireClosedCompletion(good,certificate,'whole'));
 assert.throws(()=>requireClosedCompletion(good,certificate.replace(/theorem source_eq0.*?\n#print axioms source_eq0\n/,''),'whole',1));
 for(const patch of [{stdout:''},{stdout:stdout.split('\n').slice(1).join('\n')},{stdout:stdout+'sorryAx'},{stdout:stdout+stdout},{status:1},{signal:'SIGINT'}])assert.throws(()=>requireClosedCompletion({...good,...patch},certificate,'whole',1));
 for(const source of ['',certificate.replace('#print axioms callee_eq0','-- omitted'),certificate+certificate])assert.throws(()=>requireClosedCompletion(good,source,'whole',1));
});

test('byte-only policy explicitly retains every callee and forbids source claims',()=>{
 const callee=certificate.split('theorem source_eq')[0];
 requireClosedCompletion({...good,stdout:stdout.replace(/.*source_eq0.*\n/,'')},callee,'byte',1,'callee-only');
 assert.throws(()=>requireClosedCompletion(good,certificate,'byte',1,'callee-only'));
 assert.throws(()=>requireClosedCompletion({...good,stdout:stdout.split('\n').slice(1).join('\n')},callee,'byte',1,'callee-only'));
});

test('bounded inventory and immediate print placement fail closed',()=>{
 for(const count of [0,257,Number.MAX_SAFE_INTEGER,1.5])assert.throws(()=>requireClosedCompletion(good,certificate,'count',count));
 const directive='#print axioms callee_eq0\n';
 for(const altered of [
  directive+certificate.replace(directive,''),
  certificate.replace(directive,'')+directive,
  certificate.replace(directive,'#check Nat\n'+directive),
  certificate.replace(directive,''),
  certificate.replace(directive,directive+directive),
 ])assert.throws(()=>requireClosedCompletion(good,altered,'placement',1));
 requireClosedCompletion(good,certificate.replace('by trivial\n#print','by\n  trivial\n\n#print'),'indented',1);
});

test('one excluded source is explicit, bounded and preserves all other declarations and ledgers',()=>{
 const kept=certificate.replace(/theorem source_eq0.*?\n#print axioms source_eq0\n/,'');
 const output={...good,stdout:stdout.replace(/.*source_eq0.*\n/,'')};
 requireClosedCompletion(output,kept,'selected',1,{kind:'source-excluded',index:0});
 for(const mode of [{kind:'source-excluded'}, {kind:'source-excluded',index:-1}, {kind:'source-excluded',index:1}, {kind:'source-excluded',index:0.5}, {kind:'source-excluded',index:0,extra:true}, {kind:'other',index:0}, {kind:'source-excluded',index:0,[Symbol('x')]:true}])assert.throws(()=>requireClosedCompletion(output,kept,'selected',1,mode));
 assert.throws(()=>requireClosedCompletion(output,'','selected',1,{kind:'source-excluded',index:0}));
 assert.throws(()=>requireClosedCompletion(good,kept,'selected',1,{kind:'source-excluded',index:0}));
 assert.throws(()=>requireClosedCompletion(output,certificate,'selected',1,{kind:'source-excluded',index:0}));
});

// Synthetic process/text controls only; fresh real Lean checks are separate.
import {requireSingleCompletion} from './aeneas_completion.mjs';
const singleCertificate='namespace AeneasScalarArtifact\ntheorem source_eq : True := by\n  trivial\n#print axioms source_eq\ntheorem json_matches : True := by trivial\n#print axioms json_matches\nend AeneasScalarArtifact\n';
const singleStdout="'AeneasScalarArtifact.source_eq' depends on axioms: [propext]\n'AeneasScalarArtifact.json_matches' does not depend on any axioms\n";
const singleGood={status:0,signal:null,stdout:singleStdout,stderr:''};
test('single-root requires both actual source and byte completion, including axiom-free byte proofs',()=>{
 requireSingleCompletion(singleGood,singleCertificate);
 for(const name of ['source_eq','json_matches']){
  const lines=singleStdout.split('\n').filter(line=>!line.startsWith("'AeneasScalarArtifact."+name+"'"));
  assert.throws(()=>requireSingleCompletion({...singleGood,stdout:lines.join('\n')},singleCertificate));
 }
 for(const patch of [{stdout:''},{stdout:singleStdout.replaceAll('AeneasScalarArtifact','Other')},{stdout:singleStdout+singleStdout},{stdout:singleStdout.replace(/.*json_matches.*\n/,'') ,stderr:singleStdout},{status:1},{signal:'SIGINT'},{error:new Error('spawn failed')},{stdout:singleStdout+'sorryAx'},{stderr:'maximum recursion depth has been reached'}])assert.throws(()=>requireSingleCompletion({...singleGood,...patch},singleCertificate));
});
test('single-root requires exactly the two named declarations and their immediate print commands',()=>{
 for(const name of ['source_eq','json_matches']){
  const directive='#print axioms '+name+'\n';
  for(const source of [singleCertificate.replace(directive,''),singleCertificate.replace(directive,'#check Nat\n'+directive),singleCertificate.replace(directive,directive+directive),singleCertificate.replace('theorem '+name,'theorem wrong_'+name)])assert.throws(()=>requireSingleCompletion(singleGood,source));
 }
 assert.throws(()=>requireSingleCompletion(singleGood,singleCertificate+'theorem unexpected : True := by trivial\n'));
 assert.throws(()=>requireSingleCompletion({...singleGood,stdout:singleStdout+"'AeneasScalarArtifact.extra' does not depend on any axioms\n"},singleCertificate));
});

// These processes exercise the actual CLI and output pipes. Their text is
// synthetic and makes no claim about a Lean theorem.
import {spawnSync} from 'node:child_process';
import {mkdtempSync,writeFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
test('positive checker preserves both process streams and requires successful completion',t=>{
 const dir=mkdtempSync(join(tmpdir(),'positive-check-'));
 t.after(()=>rmSync(dir,{recursive:true,force:true}));
 const proof=join(dir,'Test.lean'),unit=join(dir,'unit.json');
 writeFileSync(unit,JSON.stringify({functions:[{}]}));
 writeFileSync(join(dir,'lean'),`#!/usr/bin/env node
const {mode,ledger}=process.env;
require('node:assert/strict').deepEqual(process.argv.slice(2,-1),['-j1','-M4096','-DElab.async=false','-DwarningAsError=true']);
if(mode==='signal')process.kill(process.pid,'SIGTERM');
else if(mode==='exit1'){
 process.stdout.write('proof details\\n'+'x'.repeat(1100000)+'\\nfinal diagnostic π\\n');
 process.stderr.write('Lean stderr\\n');
 process.exitCode=1;
}else {
 process.stdout.write(mode==='incomplete'?'':ledger);
 if(mode==='resource')process.stderr.write('excessive memory consumption\\n');
}
`,{mode:0o700});
 function check(mode,single){
  writeFileSync(proof,single?singleCertificate:certificate);
  const cli=fileURLToPath(new URL('./aeneas_completion.mjs',import.meta.url));
  const result=spawnSync(process.execPath,[cli,single?'--single':unit,proof],{
   encoding:'utf8',maxBuffer:4*1024*1024,timeout:30000,
   env:{...process.env,PATH:mode==='missing'?dir+'/missing':dir+':'+process.env.PATH,
     mode,ledger:single?singleStdout:stdout}
  });
  assert.equal(result.error,undefined);assert.equal(result.signal,null);
  assert.equal(result.status,mode==='ok'?0:1,result.stderr.slice(-500));
  if(mode==='ok'){
   assert.equal(result.stderr,'');assert.equal(result.stdout,single?singleStdout:stdout);
   return;
  }
  assert(result.stderr.includes('Lean positive check failed'));
  assert(result.stderr.includes(JSON.stringify(proof)));
  if(mode==='exit1'){
   assert.equal(result.stdout,'proof details\n'+'x'.repeat(1100000)+'\nfinal diagnostic π\n');
   assert.match(result.stderr,/Lean stderr\n/);
   assert.match(result.stderr,/"status":1,"signal":null,"error":null/);
   assert.match(result.stderr,/expected normal successful exit0/);
  }else if(mode==='resource'){
   assert.match(result.stderr,/excessive memory consumption/);
   assert.match(result.stderr,/process\/resource failure is not proof success/);
  }else if(mode==='incomplete')assert.match(result.stderr,/final completion ledger missing/);
  else if(mode==='signal')assert.match(result.stderr,/"status":null,"signal":"SIGTERM"/);
  else assert.match(result.stderr,/spawn lean ENOENT/);
 }
 for(const single of [true,false])for(const mode of ['ok','exit1','signal','missing','resource','incomplete'])check(mode,single);
});
