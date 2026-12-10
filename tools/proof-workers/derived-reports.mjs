// Only this pinned driver's audit report has derived hashes/lengths compared.
// Every scalar is first bound to retained RAW bytes. Program artifacts remain
// exact except their separately reviewed provenance/IO metadata substitutions.
import {createHash}from'node:crypto';
import {posix}from'node:path';
import {unsignedRevision}from'./source-specs.mjs';
import {normalizeInput,jsonSpans,applyMetadataEdits}from'./normalize-inputs.mjs';
const sha=b=>createHash('sha256').update(b).digest('hex');
const reportPath='target/browser-fixtures/aeneas-unsigned/report.json';
const names=['Artifact.lean','Unsigned.lean','Unsigned.llbc','unit.json'];
const keys=['source','pointerWidthsAdmitted','coreProfile','sourceFunctions','positiveByteCertificates','syntacticByteMutationRejections','coherentSourceForgeriesRejected','admissionRefusals','nativeCoreOxcCases','proofArgs','certificatesOnly','files'].sort();
export const isDerivedReport=(path,revision)=>revision===unsignedRevision&&path===reportPath;
export function normalizeDerivedReport({path,revision,bytes,prefixes,lookup}){
 if(!isDerivedReport(path,revision))throw Error('Unreviewed derived report');
 const text=bytes.toString('utf8');if(!Buffer.from(text).equals(bytes))throw Error('Derived report is not UTF8');
 const data=JSON.parse(text),spans=jsonSpans(text),edits=[],bindings=[];
 if(JSON.stringify(Object.keys(data).sort())!==JSON.stringify(keys)||data.source!=='actual fresh host Rust extraction'||data.sourceFunctions!==13||!data.files||JSON.stringify(Object.keys(data.files).sort())!==JSON.stringify(names))throw Error('Derived report schema changed');
 for(const name of names){
  const entry=data.files[name];if(!entry||JSON.stringify(Object.keys(entry).sort())!==JSON.stringify(['bytes','sha256'])||!Number.isSafeInteger(entry.bytes)||entry.bytes<0||!/^[a-f0-9]{64}$/.test(entry.sha256))throw Error('Derived source digest schema changed');
  const sourcePath=posix.join(posix.dirname(path),name),source=lookup(sourcePath);
  if(!source||!Buffer.isBuffer(source.bytes))throw Error('Derived source artifact missing: '+sourcePath);
  const rawSha256=sha(source.bytes);if(entry.bytes!==source.bytes.length||entry.sha256!==rawSha256)throw Error('Derived digest does not bind raw source bytes: '+sourcePath);
  const normalized=normalizeInput(sourcePath,source.bytes,prefixes,{role:source.role??'raw'}),canonicalSha256=sha(normalized.bytes);
  const binding={path:sourcePath,rawSha256,rawBytes:source.bytes.length,canonicalSha256,canonicalBytes:normalized.bytes.length,sourceMetadataEdits:normalized.edits};bindings.push(binding);
  for(const [field,value]of[['bytes',normalized.bytes.length],['sha256',canonicalSha256]]){
   const pointer='/files/'+name+'/'+field,span=spans.get(pointer);if(!span)throw Error('Derived report scalar span missing');
   if(entry[field]===value)continue;
   edits.push({start:span.start,end:span.end,before:text.slice(span.start,span.end),after:JSON.stringify(value),pointer,kind:'raw-bound derived audit digest',source:binding});
  }
 }
 return{bytes:Buffer.from(applyMetadataEdits(text,edits)),edits,bindings};
}
