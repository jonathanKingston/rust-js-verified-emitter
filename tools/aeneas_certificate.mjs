// Test-only mutations of generated certificates. Keep every byte witness in sync
// so a source-forgery test cannot pass because an incidental encoding chunk broke.
import assert from 'node:assert/strict';
export function mutateCertificate(certificate, termFrom, termTo, jsonFrom, jsonTo) {
  assert(certificate.includes(termFrom),'Missing IR mutation target');
  let changedBytes=0;
  const updated=certificate.replaceAll(termFrom,termTo).replace(
    /\(String\.ofList \[((?:Char\.ofNat \d+(?:,|(?=\])))*?)\]\)/g,
    (whole,characters)=>{
      const text=characters?characters.split(',').map(c=>String.fromCodePoint(Number(c.slice('Char.ofNat '.length)))).join(''):'';
      if(!text.includes(jsonFrom))return whole;
      changedBytes++;
      return '(String.ofList ['+[...text.replaceAll(jsonFrom,jsonTo)].map(c=>'Char.ofNat '+c.codePointAt(0)).join(',')+'])';
    });
  assert(changedBytes>0,'No encoding witnesses mutated');
  return updated;
}
export function withoutSourceProofs(certificate) {
  let removed=0;
  const result=certificate.replace(/^theorem source_eq\d+\b[\s\S]*?^#print axioms source_eq\d+\n/gm,()=>{removed++;return ''});
  assert(removed>0,'No source proofs found');
  assert(!result.includes('theorem source_eq'),'Unrecognized source proof format');
  return result;
}
