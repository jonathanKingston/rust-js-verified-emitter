import test from 'node:test';
import assert from 'node:assert/strict';
import {requireLeanRejection} from './lean_rejection.mjs';
const failure={status:1,signal:null,stdout:'Artifact.lean:1:0: error: unresolved scalar equivalence',stderr:''};
test('accepts an actual checking error and preserves its diagnostic',()=>{
 assert.equal(requireLeanRejection(failure),failure.stdout);
});
test('does not mistake success, a signal, startup failure or resource exhaustion for checking',()=>{
 for(const result of [
  {...failure,status:0}, {...failure,status:null,signal:'SIGTERM'},
  {...failure,error:new Error('ENOENT')}, {...failure,stdout:''},
  ...['maximum number of heartbeats (4000000) has been reached','maximum recursion depth has been reached','out of memory','stack overflow','interrupted','deterministic timeout','(deterministic) timeout at isDefEq','memory limit exceeded','excessive memory consumption'].map(message=>({...failure,stdout:'error: '+message})),
 ])assert.throws(()=>requireLeanRejection(result));
});
