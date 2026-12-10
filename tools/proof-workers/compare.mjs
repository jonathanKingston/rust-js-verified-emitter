// Compare against a separately traced ORIGINAL serial build, never against a
// coverage list manufactured by the same candidate whose omissions are tested.
import {readFileSync,readdirSync,statSync} from 'node:fs';
import {join,relative,resolve} from 'node:path';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {exactMultiset} from './identities.mjs';
import {normalizeInput} from './normalize-inputs.mjs';
import {isDerivedReport,normalizeDerivedReport} from './derived-reports.mjs';
const hash=data=>createHash('sha256').update(data).digest('hex');
export function compareRuns(reference,candidate){
 const errors=[];
 if(reference.manifest.kind!=='original-serial-build-candidate')errors.push('reference is not original serial adapter');
 if(!reference.result.valid||!candidate.result.valid)errors.push('run invalid/incomplete');
 if(reference.manifest.sourceTreeHash!==candidate.manifest.sourceTreeHash||reference.manifest.buildHash!==candidate.manifest.buildHash)errors.push('source/build identity mismatch');
 if(JSON.stringify(reference.manifest.toolingHashes)!==JSON.stringify(candidate.manifest.toolingHashes))errors.push('tooling identity mismatch');
 if(reference.manifest.preparedImportIdentity!==candidate.manifest.preparedImportIdentity)errors.push('prepared import identity mismatch');
 if(JSON.stringify(exactMultiset(reference.result.invocations))!==JSON.stringify(exactMultiset(candidate.result.invocations)))errors.push('complete invocation identity/outcome multiset mismatch');
 if(!reference.result.invocations.length||reference.result.invocations.some(i=>!i.identity||!i.complete))errors.push('reference lacks complete strict identity records');
 if(candidate.manifest.requiredSuiteFamilies.some(id=>!candidate.result.completed.includes(id)))errors.push('candidate suite family not completed');
 const payloadHashes=report=>new Set(report.result.invocations.flatMap(record=>(record.inputHashes??[]).filter(input=>input.role==='include-payload').map(input=>input.sha256)));
 const refPayloadHashes=payloadHashes(reference),candidatePayloadHashes=payloadHashes(candidate);
 const refArtifacts=reference.buildArtifacts??[],candidateArtifacts=candidate.buildArtifacts??[];
 const derived=(report,artifact,all,payloads)=>normalizeDerivedReport({path:artifact.path,revision:report.manifest.baseline,bytes:raw(artifact),prefixes:report.prefixes,lookup:path=>{const source=all.find(a=>a.path===path);if(!source)throw Error('Derived source artifact absent');return{bytes:raw(source),role:payloads.has(source.rawSha256)?'include-payload':source.role??'raw'};}});
 function raw(artifact){if(!artifact.rawBlob)throw Error('Raw artifact bytes missing');const bytes=readFileSync(artifact.rawBlob);if(hash(bytes)!==artifact.rawSha256)throw Error('Raw artifact hash mismatch');return bytes;}

 if(!refArtifacts.length||!candidateArtifacts.length)errors.push('missing publication-barrier artifact snapshot');
 if(refArtifacts.length!==candidateArtifacts.length)errors.push('artifact count mismatch');
 for(let i=0;i<Math.min(refArtifacts.length,candidateArtifacts.length);i++){
  const a=refArtifacts[i],b=candidateArtifacts[i];if(a.path!==b.path){errors.push('artifact path mismatch');continue;}
  if(isDerivedReport(a.path,reference.manifest.baseline)||isDerivedReport(b.path,candidate.manifest.baseline)){
   try{const na=derived(reference,a,refArtifacts,refPayloadHashes),nb=derived(candidate,b,candidateArtifacts,candidatePayloadHashes);if(hash(na.bytes)!==hash(nb.bytes))throw Error('Derived report changed beyond raw-bound metadata');}catch(error){errors.push(a.path+': '+error.message);}continue;
  }
  if(a.rawSha256===b.rawSha256)continue;
  // Raw differences are acceptable only after re-reading both retained blobs,
  // validating their raw hashes and recomputing narrow format-aware edits.
  try{
   if(!a.rawBlob||!b.rawBlob)throw Error('raw artifact bytes missing');
   const rawA=readFileSync(a.rawBlob),rawB=readFileSync(b.rawBlob);
   if(hash(rawA)!==a.rawSha256||hash(rawB)!==b.rawSha256)throw Error('raw artifact hash mismatch');
   const na=normalizeInput(a.path,rawA,reference.prefixes,{role:refPayloadHashes.has(a.rawSha256)?'include-payload':a.role??'raw'}),nb=normalizeInput(b.path,rawB,candidate.prefixes,{role:candidatePayloadHashes.has(b.rawSha256)?'include-payload':b.role??'raw'});
   if(!na.edits.length&&!nb.edits.length)throw Error('nonmetadata artifact bytes changed');
   if(hash(na.bytes)!==hash(nb.bytes))throw Error('artifact payload changed beyond allowlisted metadata');
  }catch(error){errors.push(a.path+': '+error.message);}
 }
 return {equivalent:errors.length===0,errors,referenceArtifacts:refArtifacts,candidateArtifacts,authoritativeFullGate:false,requiresOriginalFullGate:true};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(resolve(process.argv[1])).href){const [reference,candidate]=process.argv.slice(2).map(path=>JSON.parse(readFileSync(path,'utf8')));console.log(JSON.stringify(compareRuns(reference,candidate),null,2));}
