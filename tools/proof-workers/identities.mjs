// Identity bookkeeping only: declared absolute directory-prefix substitutions;
// no term, operation, literal, proof or source semantic normalization.
import {existsSync,readFileSync,writeFileSync,mkdirSync,readdirSync,statSync} from 'node:fs';
import {resolve,join,dirname,basename,relative} from 'node:path';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {canonical} from './paths.mjs';
import {literalIncludes,imports as leanImports} from './lean-inputs.mjs';
import {normalizeInput} from './normalize-inputs.mjs';
export {canonical} from './paths.mjs';
export const hash=bytes=>createHash('sha256').update(bytes).digest('hex');
export function callerNamespace(){
 try{
  const rows=execFileSync('/bin/ps',['-ww','-axo','pid=,ppid=,command='],{encoding:'utf8',timeout:3000}).trim().split('\n').map(line=>{const m=line.trim().match(/^(\d+)\s+(\d+)\s+(.*)$/);return m?{pid:+m[1],ppid:+m[2],command:m[3]}:null;}).filter(Boolean);
  const byPid=new Map(rows.map(r=>[r.pid,r])),names=[];
  let pid=process.ppid;
  while(byPid.has(pid)){
   const row=byPid.get(pid);
   const match=row.command.match(/^(?:\S*\/)?(?:node|python(?:3(?:\.\d+)?)?)\s+(\S+\.(?:mjs|py))(?:\s|$)/);
   if(match&&match[1].includes('/tools/')&&!match[1].includes('/proof-workers/'))names.unshift(basename(match[1]));
   pid=row.ppid;
  }
  return names.length?names.join('/'):'build';
 }catch(error){throw Error('Cannot determine independent caller identity: '+error.message);}
}
export function declarePrefixes(env,namespace,paths){
 const prefixes=JSON.parse(env.PROOF_RUN_PREFIXES??'[]');
 const directory=env.PROOF_IDENTITY_DIRECTORY;
 if(!directory)return prefixes;
 mkdirSync(directory,{recursive:true});
 const registry=join(directory,hash(namespace)+'.json');
 const declarations=existsSync(registry)?JSON.parse(readFileSync(registry,'utf8')):[];
 // Directory names are declared, not wildcard-rewritten. Only task-owned
 // TemporaryDirectory roots explicitly beneath TMPDIR can receive labels.
 const tmp=env.PROOF_TASK_TMP;
 if(tmp)for(const path of paths){
  const suffix=relative(tmp,resolve(path));
  if(!suffix.startsWith('..')&&!suffix.startsWith('/')&&suffix.includes('/')){
   const root=join(tmp,suffix.split('/')[0]);
   if(existsSync(root)&&statSync(root).isDirectory()&&!declarations.some(d=>d[0]===root))declarations.push([root,`%TEMP:${namespace}:${declarations.length}%`]);
  }
 }
 writeFileSync(registry,JSON.stringify(declarations,null,2));
 return [...prefixes,...declarations].sort((a,b)=>b[0].length-a[0].length);
}
export function fileIdentity(path,prefixes,options={}){
 const bytes=readFileSync(path),normalized=normalizeInput(path,bytes,prefixes,options);
 return{role:options.role??'auto',path:resolve(path),logicalPath:canonical(resolve(path),prefixes),bytes:bytes.length,sha256:hash(bytes),canonicalSha256:hash(normalized.bytes),normalizationEdits:normalized.edits};
}
export function resolveInputs(argv,env,cwd=process.cwd()){
 const inputs=new Set(JSON.parse(env.PROOF_INPUT_FILES??'[]').map(path=>resolve(cwd,path))),payloads=new Set(),code=new Set();
 for(const arg of argv){const path=resolve(cwd,arg);if(existsSync(path)&&statSync(path).isFile())inputs.add(path);}
 const run=argv.indexOf('--run');
 let primaryArg=run>=0?argv[run+1]:null;
 if(run<0){const sources=[];for(let i=0;i<argv.length;i++){if(['-o','-i','-c','--root','--out','--ir','--c'].includes(argv[i])){i++;continue;}if(argv[i].startsWith('-'))continue;if(argv[i].endsWith('.lean'))sources.push(argv[i]);}if(sources.length>1)throw Error('Ambiguous Lean code inputs');primaryArg=sources[0];}
 if(!primaryArg)throw Error('No unambiguous Lean code input');
 {const primary=resolve(cwd,primaryArg);if(!existsSync(primary))throw Error('Actual Lean code input missing');code.add(primary);inputs.add(primary);}
 for(const path of code)for(const item of literalIncludes(readFileSync(path,'utf8'))){const payload=resolve(dirname(path),item.value);inputs.add(payload);payloads.add(payload);}
 const roots=[...(env.LEAN_PATH??'').split(':').filter(Boolean),...JSON.parse(env.PROOF_IMPORT_ROOTS??'[]')];
 const names=new Set();
 // Only actual source modules are code. Included bytes and runtime data may be
 // named .lean/.llbc without becoming imports or normalization candidates.
 for(const path of code)for(const name of leanImports(readFileSync(path,'utf8')))names.add(name);
 const exporter=argv.findIndex(a=>/(?:Run|Export)AeneasScalar\.lean$/.test(a));
 if(exporter>=0){const next=argv[exporter+1];if(next==='--batch')names.add(argv[exporter+2]);else if(next)names.add(next);}
 const imports=[],adjacentSources=new Set();
 for(const name of [...names].sort()){
  const found=roots.map(root=>join(root,...name.split('.'))+'.olean').find(existsSync);
  if(!found){imports.push({module:name,unresolved:true});continue;}
  imports.push({module:name,path:found});
  const source=found.replace(/\.olean$/,'.lean');if(existsSync(source)){inputs.add(source);adjacentSources.add(source);}
 }
 const roles=new Map([...inputs].map(path=>[path,payloads.has(path)?'include-payload':code.has(path)||adjacentSources.has(path)?'lean-code':path.endsWith('.llbc')?'llbc-metadata':'opaque-data']));
 if(exporter>=0&&argv[exporter+1]==='--batch'&&argv[exporter+3]){const request=resolve(cwd,argv[exporter+3]);if(!payloads.has(request))roles.set(request,'exporter-batch');}
 return{inputs:[...inputs].sort(),imports,roles,payloads:[...payloads],code:[...code]};
}
export function invocationIdentity({argv,env,cwd,namespace}){
 const resolved=resolveInputs(argv,env,cwd);
 const prefixes=declarePrefixes(env,namespace,[...argv.filter(a=>a.startsWith('/')),...resolved.inputs,...resolved.imports.flatMap(i=>i.path?[i.path]:[])]);
 const inputHashes=resolved.inputs.map(path=>fileIdentity(path,prefixes,{role:resolved.roles.get(path)??'opaque-data'}));
 const importHashes=resolved.imports.map(i=>i.path?{module:i.module,...fileIdentity(i.path,prefixes)}:i);
 const logicalArgv=argv.map(arg=>canonical(arg,prefixes));
 const role=argv.includes('--run')?'runtime':argv.includes('-o')?'compile':'kernel';
 const identity={namespace,role,cwd:canonical(cwd,prefixes),argv:logicalArgv,inputs:inputHashes.map(i=>({path:i.logicalPath,role:i.role,sha256:i.canonicalSha256})).sort((a,b)=>a.path.localeCompare(b.path)||a.role.localeCompare(b.role)||a.sha256.localeCompare(b.sha256)),imports:importHashes.map(i=>i.unresolved?{module:i.module,unresolved:true}:{module:i.module,path:i.logicalPath,sha256:i.sha256}).sort((a,b)=>a.module.localeCompare(b.module)||(a.path??'').localeCompare(b.path??'')),preparedImports:env.PROOF_PREPARED_IMPORT_IDENTITY??null,sourceTree:env.PROOF_TRACKED_SOURCE_HASH??null};
 return {checkId:`${namespace}/${role}/${hash(JSON.stringify(identity))}`,identity,inputHashes,importHashes,prefixDeclarations:prefixes,unresolvedImports:importHashes.filter(i=>i.unresolved).map(i=>i.module)};
}
export function exactMultiset(records){return records.map(record=>JSON.stringify({checkId:record.checkId,identity:record.identity,status:record.status,signal:record.signal,invalid:!!record.invalid,failureCategory:record.failureCategory??null,axiomLedgerLines:record.axiomLedgerLines??[]})).sort();}
