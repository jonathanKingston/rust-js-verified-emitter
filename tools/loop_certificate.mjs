// Test-only coherent loop forgeries. Preserve unrelated functions and witnesses,
// while changing every IR copy in the selected source obligation.
import assert from 'node:assert/strict';
import {mutateProgramCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
export function forgeLoopCertificate(certificate,json,from,to,jsonFrom,jsonTo) {
 const programs=[...certificate.matchAll(/^def program(\d+) : Tree := .*$/gm)].filter(m=>m[0].includes(from));
 assert.equal(programs.length,1,'Loop mutation program missing or ambiguous');
 assert.equal(json.split(jsonFrom).length,2,'Loop mutation JSON missing or ambiguous');
 const index=Number(programs[0][1]);
 let forged=mutateProgramCertificate(certificate,index,from,to,jsonFrom,jsonTo);
 // Explicit copies must agree with the changed program, rather than producing
 // an incidental stale change/application error in the complete source proof.
 const step=new RegExp('^theorem loopStep_eq'+index+'\\b[\\s\\S]*?(?=^theorem source_eq'+index+'\\b)','gm');
 const source=new RegExp('^theorem source_eq'+index+'\\b[\\s\\S]*?^#print axioms source_eq'+index+'\\n','gm');
 const steps=[...forged.matchAll(step)],sources=[...forged.matchAll(source)];
 assert.equal(sources.length,1,'Selected loop source proof missing or ambiguous');
 if(programs[0][0].includes('(.loop '))assert.equal(steps.length,1,'Selected loop step proof missing or ambiguous');
 else assert.equal(steps.length,0,'Unexpected loop step proof');
 for(const [pattern,blocks] of [[step,steps],[source,sources]]){
  if(blocks.length===0)continue;
  assert.equal((blocks[0][0].match(/^theorem /gm)||[]).length,1,'Unexpected theorem inside selected proof');
  if(steps.length)assert.equal(blocks[0][0].split(from).length,pattern===step?2:3,'Selected loop proof IR copies changed');
  forged=forged.replace(pattern,block=>block.replaceAll(from,to));
 }
 assert.notEqual(forged,certificate,'Loop mutation did not change certificate');
 return {certificate:forged,json:json.replace(jsonFrom,jsonTo),program:index};
}
export function withoutLoopSourceProofs(certificate) {
 const expected=[...certificate.matchAll(/^theorem loopStep_eq\d+\b/gm)].length;
 assert(expected>0,'No loop step proofs found');
 let removed=0;
 const result=withoutSourceProofs(certificate).replace(/^theorem loopStep_eq\d+\b[\s\S]*?^  scalar_finish \[[^\n]*\]\n/gm,()=>{removed++;return ''});
 assert.equal(removed,expected,'Unrecognized loop step proof format');
 assert(!result.includes('theorem loopStep_eq'),'Loop source proof remained');
 return result;
}
export function repairLeafWitnesses(certificate,index,term,rule,count) {
 assert(Number.isSafeInteger(index)&&index>=0,'Invalid leaf program');
 const roots=[...certificate.matchAll(/^theorem program_bytes(\d+) : encode program\d+ = .* using bytes_chunk(\d+)$/gm)];
 assert(roots[index]&&Number(roots[index][1])===index,'Missing leaf program byte root');
 const first=index===0?0:Number(roots[index-1][2])+1,last=Number(roots[index][2]);
 const lines=certificate.split('\n');let repaired=0;
 for(let i=0;i<lines.length;i++)if(lines[i].startsWith('theorem bytes_chunk')&&lines[i].includes(' : encode '+term+' = ')){
  const id=Number(lines[i].match(/^theorem bytes_chunk(\d+) : /)?.[1]);
  if(!(id>=first&&id<=last))continue;
  assert(lines[i].endsWith(':= by'),'Unexpected leaf proof header');
  assert(lines[i+1]?.startsWith('  byte_node '+rule+' ['),'Unexpected leaf encoder rule');
  lines[i]=lines[i].replace(/:= by$/,':= by rfl');lines[i+1]='';repaired++;
 }
 assert.equal(repaired,count,'Leaf witness count changed');return lines.join('\n');
}
