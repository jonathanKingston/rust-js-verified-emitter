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
