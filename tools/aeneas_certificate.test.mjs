import {test} from 'node:test';
import assert from 'node:assert/strict';
import {mutateCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
const chars=s=>'(String.ofList ['+[...s].map(c=>'Char.ofNat '+c.codePointAt(0)).join(',')+'])';
test('source mutations update all duplicate IR and byte witnesses, preserving Unicode',()=>{
 const before='(.field 1 0 e) '+chars('😀["field",1,0,')+'\n(.field 1 0 e) '+chars('["field",1,0,');
 const after=mutateCertificate(before,'(.field 1 0 ','(.field 1 1 ','["field",1,0,','["field",1,1,');
 assert.equal(after,'(.field 1 1 e) '+chars('😀["field",1,1,')+'\n(.field 1 1 e) '+chars('["field",1,1,'));
 assert.throws(()=>mutateCertificate(before,'missing','x','y','z'));
 assert.throws(()=>mutateCertificate(before,'(.field','(.not','missing','z'));
});
test('byte-only control removes source proofs and retains the exact JSON theorem',()=>{
 const source='theorem source_eq0 (x : Nat) : x = x := by\n rfl\n#print axioms source_eq0\ntheorem bytes_chunk0 : True := by trivial\ntheorem source_eq1 : True := by\n trivial\n#print axioms source_eq1\ntheorem json_matches : True := by trivial\n';
 assert.equal(withoutSourceProofs(source),'theorem bytes_chunk0 : True := by trivial\ntheorem json_matches : True := by trivial\n');
 assert.throws(()=>withoutSourceProofs('theorem json_matches : True := by trivial'));
});
