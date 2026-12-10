// Textual certificate harness controls; these are not kernel proof checks.
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {mutateCertificate,mutateProgramCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {forgeClosedCall} from './closed_call_certificate.mjs';
import {requireLeanSuccess} from './lean_rejection.mjs';
const chars=s=>'(String.ofList ['+[...s].map(c=>'Char.ofNat '+c.codePointAt(0)).join(',')+'])';
test('all duplicated scalar IR/byte witnesses mutate and preserve Unicode',()=>{
 const before='(.not (.param 0)) '+chars('😀["not",["param",0]]')+'\n(.not (.param 0)) '+chars('["not",["param",0]]');
 const after=mutateCertificate(before,'(.param 0)','(.param 1)','["param",0]','["param",1]');
 assert.equal(after,'(.not (.param 1)) '+chars('😀["not",["param",1]]')+'\n(.not (.param 1)) '+chars('["not",["param",1]]'));
 assert.throws(()=>mutateCertificate(before,'missing','x','y','z'));
 assert.throws(()=>mutateCertificate(before,'(.not','(.ret','missing','z'));
 assert.throws(()=>mutateCertificate(before,'(.not','(.not','x','y'));
 assert.throws(()=>mutateCertificate(before,'(.not','(.ret','x','x'));
});
test('byte-only control removes every source proof and fails on format drift',()=>{
 const source='theorem source_eq0 (x : Nat) : x = x := by\n rfl\n#print axioms source_eq0\ntheorem bytes_chunk0 : True := by trivial\ntheorem source_eq1 : True := by\n trivial\n#print axioms source_eq1\ntheorem json_matches : True := by trivial\n';
 assert.equal(withoutSourceProofs(source),'theorem bytes_chunk0 : True := by trivial\ntheorem json_matches : True := by trivial\n');
 assert.throws(()=>withoutSourceProofs('theorem json_matches : True := by trivial'));
 assert.throws(()=>withoutSourceProofs(source.replace('#print axioms source_eq1','unrecognized source boundary')));
});
const from='["param",1],["param",0]',to='["param",0],["param",1]';
function certificate(){
 const body='["call","callee",['+from+']]';
 return 'def program0 : Tree := (.call "callee" [(.param 1),(.param 0)])\ndef program1 : Tree := (.ret .unit)\n'+
  `theorem bytes_chunk0 : encode (.call "callee" [(.param 1),(.param 0)]) = ${chars(body)} := by rfl\n`+
  `theorem bytes_chunk1 : encode (.ret .unit) = ${chars('["ret",["unit"]]')} := by rfl\n`+
  `theorem program_bytes0 : encode program0 = ${chars(body)} := by simpa only [program0] using bytes_chunk0\n`+
  `theorem program_bytes1 : encode program1 = ${chars('["ret",["unit"]]')} := by simpa only [program1] using bytes_chunk1\n`;
}
test('closed-call uniqueness is scoped to program definitions, all selected witnesses change',()=>{
 const before=certificate(),forged=forgeClosedCall(before,'{"body":['+from+']}');
 assert(forged.certificate.includes('def program0 : Tree := (.call "callee" [(.param 0),(.param 1)])'));
 assert(forged.certificate.includes(chars('["call","callee",['+to+']]')));
 for(const line of before.split('\n').filter(x=>x.includes('program1')||x.startsWith('theorem bytes_chunk1')))assert(forged.certificate.includes(line));
 assert.equal(forged.json,'{"body":['+to+']}');
});
test('missing/ambiguous program, JSON, chunk identities and no-op mutations fail closed',()=>{
 const before=certificate(),json='['+from+']';
 for(const altered of [before.replace('def program0 : Tree :=','def other0 : Tree :='),before.replace('def program1 : Tree := (.ret .unit)','def program1 : Tree := (.call "callee" [(.param 1),(.param 0)])'),before.replace('using bytes_chunk0','using bytes_chunk4'),before.replace('def program1','def program0'),before.replace('theorem bytes_chunk1','theorem bytes_chunk3')])assert.throws(()=>forgeClosedCall(altered,json));
 for(const altered of ['missing',json+json])assert.throws(()=>forgeClosedCall(before,altered));
 assert.throws(()=>mutateProgramCertificate(before,0,'x','x','a','b'));
});

test('positive byte controls require clean captured success, including exit0 resource failures',()=>{
 const good={status:0,signal:null,stdout:'checked axioms',stderr:''};requireLeanSuccess(good,'positive','checked axioms');
 assert.throws(()=>requireLeanSuccess(good));
 for(const stdout of ['', 'checked axioms sorryAx'])assert.throws(()=>requireLeanSuccess({...good,stdout},'positive','checked axioms'));
 assert.throws(()=>requireLeanSuccess({...good,stdout:'',stderr:'checked axioms'},'positive','checked axioms'));
 for(const patch of [{status:1},{signal:'SIGKILL'},{error:new Error('spawn')},{stdout:undefined},{stderr:undefined},{stdout:'out of memory'},{stderr:'internal Lean error'},{stdout:'maximum number of heartbeats'},{stderr:'uncaught exception: failed'}])assert.throws(()=>requireLeanSuccess({...good,...patch},'positive','checked axioms'));
});
