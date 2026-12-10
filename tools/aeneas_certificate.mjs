// Test-only mutations of generated certificates. Keep every byte witness in sync
// so a source-forgery test cannot pass because an incidental encoding chunk broke.
import assert from 'node:assert/strict';
export function mutateCertificate(certificate, termFrom, termTo, jsonFrom, jsonTo) {
  assert(typeof termFrom==='string'&&termFrom.length>0&&termFrom!==termTo,'Noop IR mutation');
  assert(typeof jsonFrom==='string'&&jsonFrom.length>0&&jsonFrom!==jsonTo,'Noop byte mutation');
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
  assert.notEqual(updated,certificate,'Certificate mutation did not change bytes');
  return updated;
}
export function withoutSourceProofs(certificate) {
  let removed=0;
  const result=certificate.replace(/^theorem source_eq\d+\b[\s\S]*?^#print axioms source_eq\d+\n/gm,()=>{removed++;return ''});
  assert(removed>0,'No source proofs found');
  assert(!result.includes('theorem source_eq'),'Unrecognized source proof format');
  return result;
}

// A selected function may share an empty-tag literal with other functions.
// Mutate only its definition and contiguous compositional witness subtree.
export function mutateProgramCertificate(certificate,index,termFrom,termTo,jsonFrom,jsonTo) {
  assert(Number.isSafeInteger(index)&&index>=0,'Invalid program index');
  assert(!certificate.includes('\0'),'Unexpected certificate delimiter');
  const programs=[...certificate.matchAll(/^def program(\d+) : Tree := .*$/gm)];
  const proofs=[...certificate.matchAll(/^theorem program_bytes(\d+) : encode program(\d+) = .* using bytes_chunk(\d+)\n/gm)];
  const chunks=[...certificate.matchAll(/^theorem bytes_chunk(\d+) : /gm)];
  assert(programs.length>index&&proofs.length===programs.length,'Missing program byte witnesses');
  for(let i=0;i<programs.length;i++){
    assert.equal(Number(programs[i][1]),i,'Unexpected program order');
    assert.equal(Number(proofs[i][1]),i,'Unexpected byte witness order');
    assert.equal(Number(proofs[i][2]),i,'Byte witness names another program');
    assert(Number(proofs[i][3])>(i===0?-1:Number(proofs[i-1][3])),'Nonmonotone byte roots');
  }
  assert.equal(chunks.length,Number(proofs.at(-1)[3])+1,'Missing encoding chunks');
  for(let i=0;i<chunks.length;i++)assert.equal(Number(chunks[i][1]),i,'Unexpected encoding chunk order');
  const program=programs[index],proof=proofs[index];
  assert(termFrom.length>0&&termFrom!==termTo&&jsonFrom.length>0&&jsonFrom!==jsonTo,'Noop program mutation');
  assert.equal(program[0].split(termFrom).length,2,'Missing or ambiguous selected program term');
  const first=index===0?0:Number(proofs[index-1][3])+1,last=Number(proof[3]);
  const end=last+1<chunks.length?chunks[last+1].index:proofs[0].index;
  const sections=[{start:program.index,end:program.index+program[0].length},
    {start:chunks[first].index,end},{start:proof.index,end:proof.index+proof[0].length}];
  assert(sections[0].end<sections[1].start&&sections[1].end<=sections[2].start,'Overlapping certificate sections');
  const mutated=mutateCertificate(sections.map(s=>certificate.slice(s.start,s.end)).join('\0'),termFrom,termTo,jsonFrom,jsonTo).split('\0');
  assert.equal(mutated.length,3,'Mutation changed certificate structure');
  let result=certificate;
  for(let i=sections.length-1;i>=0;i--)result=result.slice(0,sections[i].start)+mutated[i]+result.slice(sections[i].end);
  assert.notEqual(result,certificate,'Program certificate was not changed');
  return result;
}
