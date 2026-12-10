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
 requireClosedCompletion(good,callee,'byte',1,'callee-only');
 assert.throws(()=>requireClosedCompletion(good,certificate,'byte',1,'callee-only'));
 assert.throws(()=>requireClosedCompletion({...good,stdout:stdout.split('\n').slice(1).join('\n')},callee,'byte',1,'callee-only'));
});
