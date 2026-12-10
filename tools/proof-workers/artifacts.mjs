// Freeze build outputs at publication before optional downstream checks add or
// mutate diagnostic fixtures. Raw hashes are retained alongside prefix-only IDs.
import {readFileSync,readdirSync,writeFileSync,existsSync,mkdirSync} from 'node:fs';
import {join,relative,resolve,dirname} from 'node:path';
import {pathToFileURL} from 'node:url';
import {hash} from './identities.mjs';
import {normalizeInput} from './normalize-inputs.mjs';
import {isDerivedReport,normalizeDerivedReport} from './derived-reports.mjs';
export function artifactManifest(root,prefixes,{blobDirectory,payloadPaths=[],payloadHashes=[],sourceRevision}={}){
 if(blobDirectory)mkdirSync(blobDirectory,{recursive:true});
 const output=[],payloadPathSet=new Set(payloadPaths.map(path=>resolve(path))),payloadHashSet=new Set(payloadHashes);
 function walk(directory){for(const item of readdirSync(directory,{withFileTypes:true})){const path=join(directory,item.name);if(item.isDirectory())walk(path);else if(/\.(?:mjs|mts|json|lean|llbc)$/.test(path)){const raw=readFileSync(path),role=payloadPathSet.has(resolve(path))||payloadHashSet.has(hash(raw))?'include-payload':path.endsWith('/exporter-reuse/requests.json')||/\/exporter-reuse\/bad-\d+\.json$/.test(path)?'exporter-batch':'raw',normalized=normalizeInput(path,raw,prefixes,{role}),rawSha256=hash(raw);if(blobDirectory){try{writeFileSync(join(blobDirectory,rawSha256),raw,{flag:'wx'});}catch(error){if(error.code!=='EEXIST')throw error;}}output.push({path:relative(root,path),rawSha256,canonicalSha256:hash(normalized.bytes),normalizationEdits:normalized.edits,role,rawBlob:blobDirectory?join(blobDirectory,rawSha256):null});}}}
 for(const name of ['dist','proof/generated','target/browser-fixtures','target/aeneas-loop-proof','target/aeneas-loop-export']){const dir=join(root,name);if(!existsSync(dir))throw Error('Missing applicable output family: '+name);walk(dir);}
 const byPath=new Map(output.map(item=>[item.path,item]));
 for(const item of output)if(isDerivedReport(item.path,sourceRevision)){
  const normalized=normalizeDerivedReport({path:item.path,revision:sourceRevision,bytes:readFileSync(join(root,item.path)),prefixes,lookup:path=>{const source=byPath.get(path);if(!source)throw Error('Missing derived source artifact');const bytes=readFileSync(join(root,path));if(hash(bytes)!==source.rawSha256)throw Error('Derived source changed during capture');return{bytes,role:source.role};}});
  item.role='source-digest-report';item.canonicalSha256=hash(normalized.bytes);item.normalizationEdits=normalized.edits;item.derivedSourceBindings=normalized.bindings;
 }
 return output.sort((a,b)=>a.path.localeCompare(b.path));
}
if(process.argv[1]&&import.meta.url===pathToFileURL(resolve(process.argv[1])).href){
 const payloadPaths=[],payloadHashes=[],records=join(process.env.PROOF_RUN_DIRECTORY,'lean-invocations');
 if(existsSync(records))for(const id of readdirSync(records)){const file=join(records,id,'record.json');if(existsSync(file))for(const input of JSON.parse(readFileSync(file,'utf8')).inputHashes??[])if(input.role==='include-payload'){payloadPaths.push(input.path);payloadHashes.push(input.sha256);}}
 writeFileSync(process.env.PROOF_BUILD_ARTIFACT_MANIFEST,JSON.stringify(artifactManifest(process.env.PROOF_SOURCE_ROOT,JSON.parse(process.env.PROOF_RUN_PREFIXES),{blobDirectory:join(dirname(process.env.PROOF_BUILD_ARTIFACT_MANIFEST),'artifact-blobs'),payloadPaths,payloadHashes,sourceRevision:process.env.PROOF_SOURCE_REVISION}),null,2)+'\n');
}
