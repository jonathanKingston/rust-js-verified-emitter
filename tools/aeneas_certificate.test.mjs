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

test('program-scoped empty-tag mutation preserves sibling programs and byte chunks',async()=>{
 const {mutateProgramCertificate}=await import('./aeneas_certificate.mjs');
 const from='["record",0,[]]',to='["record",1,[]]',body='["ret",'+from+']';
 const programs=[0,1].map(i=>`def program${i} : Tree := (.ret (.record 0 []))\n`).join('');
 const chunks=[0,1].map(i=>`theorem bytes_chunk${2*i} : encodeExpr (.record 0 []) = ${chars(from)} := by rfl\ntheorem bytes_chunk${2*i+1} : encode (.ret (.record 0 [])) = ${chars(body)} := by rfl\n`).join('');
 const proofs=[0,1].map(i=>`theorem program_bytes${i} : encode program${i} = ${chars(body)} := by simpa only [program${i}] using bytes_chunk${2*i+1}\n`).join('');
 const before=programs+chunks+proofs,after=mutateProgramCertificate(before,0,'(.record 0 [])','(.record 1 [])',from,to);
 assert(after.includes('def program0 : Tree := (.ret (.record 1 []))'));
 assert(after.includes('def program1 : Tree := (.ret (.record 0 []))'));
 assert(after.includes(`theorem bytes_chunk2 : encodeExpr (.record 0 []) = ${chars(from)}`));
 assert(after.includes(`theorem program_bytes1 : encode program1 = ${chars(body)}`));
 assert(after.includes(`theorem bytes_chunk0 : encodeExpr (.record 1 []) = ${chars(to)}`));
 assert.throws(()=>mutateProgramCertificate(before,2,'(.record 0 [])','(.record 1 [])',from,to));
 assert.throws(()=>mutateProgramCertificate(before.replace('using bytes_chunk1','using bytes_chunk4'),0,'(.record 0 [])','(.record 1 [])',from,to));
 assert.throws(()=>mutateProgramCertificate(before.replace('def program1','def program0'),0,'(.record 0 [])','(.record 1 [])',from,to));
});
