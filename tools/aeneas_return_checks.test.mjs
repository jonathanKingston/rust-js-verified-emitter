import {test} from 'node:test';import assert from 'node:assert/strict';
import {requirePropagation,requireReflDepth} from './aeneas_return_checks.mjs';
const file='/fixture/probe.lean',target='injected_heartbeat_target',compiled='/fixture/probe.olean';
const stdout='Lean.Meta.isDefEqStuckExceptionId : InternalExceptionId\n'+file+':7:3: error: maximum number of heartbeats (synthetic injection)\n'+"'"+target+"' depends on axioms: [sorryAx]\nINJECTION_AFTER_COMMAND\n";
const result={status:1,signal:null,stdout,stderr:''};const args={kind:'heartbeat',file,target,compiled,hasFile:()=>false};
test('exact intentionally failed resource stream is separate from accepted proof',()=>requirePropagation(result,args));
test('quiet zero, signals, startup, unrelated diagnostics and artifacts never pass',()=>{
 for(const patch of [{status:0},{status:2},{signal:'SIGKILL'},{error:new Error('spawn')},{stdout:''},{stderr:'out of memory'},{stdout:stdout+'out of memory\n'},{stdout:stdout.replace('maximum number of heartbeats (synthetic injection)','INJECTION_FELL_THROUGH')},{stdout:stdout.replace('sorryAx','propext')}])assert.throws(()=>requirePropagation({...result,...patch},args));
 assert.throws(()=>requirePropagation(result,{...args,hasFile:()=>true}));
});
test('named interrupt must expose its missing claim, never anonymous quiet success',()=>{
 const name='injected_interrupt_target',r={status:1,signal:null,stdout:'Lean.Meta.isDefEqStuckExceptionId : InternalExceptionId\n'+file+':8:2: error(lean.unknownIdentifier): Unknown constant `'+name+'`\nINJECTION_AFTER_COMMAND\n',stderr:''};
 requirePropagation(r,{...args,kind:'interrupt',target:name});
 assert.throws(()=>requirePropagation({...r,status:0,stdout:'INJECTION_AFTER_COMMAND\n'},{...args,kind:'interrupt',target:name}));
});

test('a separately proved true claim hitting depth is never false-claim evidence',()=>{
 const text="'nonSimpCopy_eq' depends on axioms: [propext]\n'known_true_resource_goal' depends on axioms: [propext]\n"+file+":17:2: error: maximum recursion depth has been reached\nuse "+String.fromCharCode(96)+"set_option maxRecDepth <num>"+String.fromCharCode(96)+" to increase limit\nuse "+String.fromCharCode(96)+"set_option diagnostics true"+String.fromCharCode(96)+" to get diagnostic information\n'scalar_finish_resource_attempt' depends on axioms: [propext, sorryAx]\n";
 const r={status:1,signal:null,stdout:text,stderr:''},a={file,compiled,hasFile:()=>false};requireReflDepth(r,a);
 assert.throws(()=>requireReflDepth({...r,stdout:text.replace('maximum recursion depth has been reached','Tactic apply failed: could not unify the conclusion of the term')},a));
 assert.throws(()=>requireReflDepth({...r,status:0},a));
 const extra=file+':17:2: error: internal exception: unsupportedSyntax\n';
 const current=text.replace(file+':17:2: error: maximum',extra.repeat(3)+file+':17:2: error: maximum');
 requireReflDepth({...r,stdout:current},a);
 for(const count of [1,2,4])assert.throws(()=>requireReflDepth({...r,stdout:text.replace(file+':17:2: error: maximum',extra.repeat(count)+file+':17:2: error: maximum')},a));
 assert.throws(()=>requireReflDepth({...r,stdout:current.replace('unsupportedSyntax','otherException')},a));
 assert.throws(()=>requireReflDepth({...r,stdout:current.replace(':17:2: error: internal',':18:2: error: internal')},a));
});
