// Textual harness tests only: these fixtures are not Lean source/proof evidence.
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {forgeLoopCertificate,withoutLoopSourceProofs,repairLeafWitnesses} from './loop_certificate.mjs';
const chars=s=>'(String.ofList ['+[...s].map(c=>'Char.ofNat '+c.codePointAt(0)).join(',')+'])';
const from='(.cont [(.local 0),(.local 1)])',to='(.cont [(.local 1),(.local 0)])';
const jf='["continue",[["local",0],["local",1]]]',jt='["continue",[["local",1],["local",0]]]';
function fixture(){return `def sourceBody := ${from}\ndef program0 : Tree := (.loop .unit [] [] ${from})\ndef program1 : Tree := (.ret .unit)\n`+
 `theorem loopStep_eq0 : eval ${from} = sourceBody := by\n  scalar_finish [sourceBody]\n`+
 `theorem source_eq0 : program0 = sourceBody := by\n  change eval ${from} = sourceBody\n  exact simulate ${from}\n#print axioms source_eq0\n`+
 `theorem source_eq1 : True := by\n  trivial\n#print axioms source_eq1\n`+
 `theorem bytes_chunk0 : encode (.loop .unit [] [] ${from}) = ${chars(jf)} := by rfl\n`+
 `theorem bytes_chunk1 : encode (.ret .unit) = ${chars('["ret",["unit"]]')} := by rfl\n`+
 `theorem program_bytes0 : encode program0 = ${chars(jf)} := by simpa only [program0] using bytes_chunk0\n`+
 `theorem program_bytes1 : encode program1 = ${chars('["ret",["unit"]]')} := by simpa only [program1] using bytes_chunk1\n`;
}
test('all selected loop/proof/witness copies change, original source and siblings do not',()=>{
 const before=fixture(),m=forgeLoopCertificate(before,jf,from,to,jf,jt);
 assert.equal(m.program,0);assert.equal(m.json,jt);
 assert(m.certificate.includes('def sourceBody := '+from));
 assert(m.certificate.includes('theorem loopStep_eq0 : eval '+to));
 assert(m.certificate.includes('change eval '+to));assert(m.certificate.includes('exact simulate '+to));
 for(const line of before.split('\n').filter(line=>line.includes('program1')||line.startsWith('theorem bytes_chunk1')))assert(m.certificate.includes(line));
 assert.equal(m.certificate.split(from).length,2,'only untouched original source retains old step');
});
test('format drift/noop/duplicate/wrong program refuse before any proof job',()=>{
 const before=fixture();
 for(const bad of [before.replace('def program0 :','def renamed0 :'),before.replace('def program1 : Tree := (.ret .unit)','def program1 : Tree := '+from),before.replace('theorem loopStep_eq0','theorem loopStep_eq9'),before.replace('exact simulate '+from,'exact simulate missing'),before.replace('#print axioms source_eq0','missing boundary'),before.replace('using bytes_chunk0','using bytes_chunk8')])assert.throws(()=>forgeLoopCertificate(bad,jf,from,to,jf,jt));
 assert.throws(()=>forgeLoopCertificate(before,jf,from,from,jf,jt));
 assert.throws(()=>forgeLoopCertificate(before,jf+jf,from,to,jf,jt));
});
test('byte-only control removes all loop source obligations and preserves witnesses',()=>{
 const before=fixture(),after=withoutLoopSourceProofs(before);
 assert(!after.includes('theorem loopStep_eq'));assert(!after.includes('theorem source_eq'));
 assert(after.includes('theorem program_bytes0'));assert(after.includes('def sourceBody'));
 assert.throws(()=>withoutLoopSourceProofs(before.replace('  scalar_finish [sourceBody]','  changed_tactic')));
});
test('leaf repair cannot rewrite a sibling witness with the same term',()=>{
 const term='(.ret (.param 1))';
 const before=[0,1].map(i=>`theorem bytes_chunk${i} : encode ${term} = ${chars('x')} := by\n  byte_node encode_add_bytes []\n`).join('')+[0,1].map(i=>`theorem program_bytes${i} : encode program${i} = ${chars('x')} := by simpa only [program${i}] using bytes_chunk${i}\n`).join('');
 const after=repairLeafWitnesses(before,0,term,'encode_add_bytes',1);
 assert(after.includes('theorem bytes_chunk0 : encode '+term+' = '+chars('x')+' := by rfl'));
 assert(after.includes('theorem bytes_chunk1 : encode '+term+' = '+chars('x')+' := by\n  byte_node encode_add_bytes []'));
 assert.throws(()=>repairLeafWitnesses(before,0,term,'wrong_rule',1));
 assert.throws(()=>repairLeafWitnesses(before,0,term,'encode_add_bytes',2));
});
