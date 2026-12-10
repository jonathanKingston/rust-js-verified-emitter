// Focused diagnostic, NOT a replacement for tools/verify.py or its full gate.
import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import {spawn} from 'node:child_process';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
const [root,bundle,out]=process.argv.slice(2);
assert(root&&bundle&&out&&process.argv.length===5,'ROOT BUNDLE FRESH_OUTPUT');
assert(!fs.existsSync(out),'diagnostic output must be fresh');
for(const dir of [out,out+'/stage',out+'/source',out+'/processes'])fs.mkdirSync(dir,{recursive:true});
const stage=out+'/stage',source=out+'/source',hash=p=>createHash('sha256').update(fs.readFileSync(p)).digest('hex');
const {requireProcessSuccess,requireLeanSuccess}=await import(pathToFileURL(root+'/tools/lean_rejection.mjs'));
const {requireClosedCompletion}=await import(pathToFileURL(root+'/tools/aeneas_completion.mjs'));
const flags=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];
const env={...process.env,LEAN_PATH:[source,stage,process.env.LEAN_PATH??''].join(':')};
const rustEnv={...process.env};for(const k of ['DYLD_LIBRARY_PATH','DYLD_FALLBACK_LIBRARY_PATH','LD_LIBRARY_PATH'])delete rustEnv[k];
const report={wholeFlags:null,wholeMemoryMiB:null,complete:false,scope:'Focused Linux scanner extraction/export/whole-positive diagnostic; not full verification',flags,platform:process.platform,arch:process.arch,leanPath:env.LEAN_PATH,models:[],commands:[]};
const save=()=>fs.writeFileSync(out+'/report.json',JSON.stringify(report,null,2)+'\n');save();
function memoryHeadroom() {
 const read=p=>{try{return fs.readFileSync(p,'utf8').trim()}catch{return null}};
 const info=read('/proc/meminfo')??'';
 const amount=name=>{const m=info.match(new RegExp('^'+name+':\\s*(\\d+)', 'm'));return m?Math.floor(Number(m[1])/65536)*64:null;};
 const limit=read('/sys/fs/cgroup/memory.max'),current=read('/sys/fs/cgroup/memory.current');
 const cgroupLimitMiB=limit&&/^\d+$/.test(limit)?Math.floor(Number(limit)/67108864)*64:null;
 const cgroupCurrentMiB=current&&/^\d+$/.test(current)?Math.ceil(Number(current)/67108864)*64:null;
 const hostTotalMiB=amount('MemTotal'),hostAvailableMiB=amount('MemAvailable');
 const cgroupAvailable=cgroupLimitMiB!==null&&cgroupCurrentMiB!==null?Math.max(0,cgroupLimitMiB-cgroupCurrentMiB):null;
 const candidates=[hostAvailableMiB,cgroupAvailable].filter(n=>n!==null);
 return {hostTotalMiB,hostAvailableMiB,cgroupLimitMiB,cgroupCurrentMiB,effectiveAvailableMiB:candidates.length?Math.min(...candidates):null};
}
function writeSafe(forced) {
 const last=report.commands.at(-1);
 const raw=last ? fs.readFileSync(last.stdout,'utf8')+'\n'+fs.readFileSync(last.stderr,'utf8') : '';
 let category=forced??report.safeFailure??'checking-failure';
 if(!forced&&!report.safeFailure){
  if(/excessive memory consumption|memory_exception|maximum.*memory|out[ -]of[ -]memory/i.test(raw))category='memory-limit';
  else if(/stack overflow|stack exhausted|maximum recursion depth/i.test(raw))category='stack';
  else if(/bad_alloc|malloc\(|double free|corrupted size|allocation failure/i.test(raw))category='allocator';
  else if(/lean_array_get_panic|_inhabitedExprDummy|internal (?:Lean|compiler) error|PANIC at/i.test(raw))category='internal-panic';
  else if(last?.signal)category='unknown-signal';
  else if(last?.error)category='spawn-failure';
  else if(last?.status===0)category='completion-failure';
  else if(!last)category='preflight-failure';
 }
 const rounded=(field)=>Math.ceil(Math.max(0,...(last?.samples??[]).map(r=>Number.parseInt(r[field]??'0',10)||0))/65536)*64;
 const label=last?.label??'';
 const phase=report.safeFailure==='insufficient-headroom'?'preflight':label.startsWith('model-')?'model':label==='charon'||label==='aeneas'?'extraction':label==='compile-scanner'?'source-compile':label==='export-scanner'?'export':label==='whole-scanner-positive'?'whole-positive':'preflight';
 const allowedSignals=['SIGABRT','SIGSEGV','SIGKILL','SIGTERM','SIGINT','SIGBUS','SIGILL'];
 fs.writeFileSync(out+'/safe-summary.json',JSON.stringify({category,phase,exit:Number.isInteger(last?.status)?last.status:null,signal:last?.signal?(allowedSignals.includes(last.signal)?last.signal:'other-signal'):null,maxRssMiB:Math.max(rounded('VmRSS'),rounded('VmHWM')),maxSwapMiB:rounded('VmSwap'),memoryLimitMiB:last?.argv?.includes('-M6144')?6144:last?.argv?.includes('-M5120')?5120:last?.argv?.includes('-M4096')?4096:null,...(report.beforeWholeMemory??memoryHeadroom())})+'\n');
}
async function invoke(label,command,args,customEnv=env){
 const prefix=out+'/processes/'+String(report.commands.length).padStart(3,'0')+'-'+label;
 const fdOut=fs.openSync(prefix+'.stdout','wx'),fdErr=fs.openSync(prefix+'.stderr','wx');
 const row={label,argv:[command,...args],cwd:root,stdout:prefix+'.stdout',stderr:prefix+'.stderr',samples:[]};
 report.commands.push(row);save();
 const result=await new Promise(resolve=>{
  const child=spawn(command,args,{cwd:root,env:customEnv,stdio:['ignore',fdOut,fdErr]});row.pid=child.pid;
  const sample=()=>{try{const text=fs.readFileSync('/proc/'+child.pid+'/status','utf8');const fields=Object.fromEntries([...text.matchAll(/^(VmRSS|VmHWM|VmSwap|VmSize|Threads):\s*(.+)$/gm)].map(m=>[m[1],m[2]]));row.samples.push({time:Date.now(),...fields});}catch{}};
  const timer=setInterval(sample,250);sample();
  let error;child.once('error',e=>{error=e;});
  child.once('close',(status,signal)=>{clearInterval(timer);fs.closeSync(fdOut);fs.closeSync(fdErr);resolve({status,signal,error,stdout:fs.readFileSync(prefix+'.stdout','utf8'),stderr:fs.readFileSync(prefix+'.stderr','utf8')});});
 });
 Object.assign(row,{status:result.status,signal:result.signal,error:result.error?.message??null,stdoutSha256:hash(prefix+'.stdout'),stderrSha256:hash(prefix+'.stderr')});save();
 return result;
}
async function run(label,command,args,e=env){const r=await invoke(label,command,args,e);requireProcessSuccess(r,label);return r;}
try{
 report.sourceScannerSha256=hash(root+'/src/scanner.rs');assert.equal(report.sourceScannerSha256,'79ccca1eefe5eaa010bd687c1219b8e9028bcf3c4a43993cec337917536caf77');
 for(const model of ['CoreByteSlices','AeneasSourceTarget','AeneasScalar','AeneasNominal','AeneasCalls','AeneasLoopState','AeneasLoopResult','AeneasFunctionalLoops','AeneasEncoding','AeneasScalarTactics','AeneasScalarMatcher','AeneasByteSlices','ExportAeneasScalar']){
  const file=root+'/proof/'+model+'.lean';fs.copyFileSync(file,stage+'/'+model+'.lean');
  await run('model-'+model,'lean',[...flags,'--root='+root+'/proof','-o',stage+'/'+model+'.olean',file]);assert(fs.existsSync(stage+'/'+model+'.olean'));
  report.models.push({model,sourceSha256:hash(file),companions:Object.fromEntries(fs.readdirSync(stage).filter(n=>n.startsWith(model+'.')).map(n=>[n,hash(stage+'/'+n)]))});save();
 }
 fs.copyFileSync(root+'/src/scanner.rs',source+'/scanner.rs');
 await run('charon',bundle+'/charon',['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast','--dest-file='+source+'/scanner.llbc','--','--crate-name=scanner','--crate-type=lib','--edition=2024','-C','overflow-checks=on',root+'/src/scanner.rs'],rustEnv);
 await run('aeneas',bundle+'/aeneas',['-backend','lean',source+'/scanner.llbc','-dest',source,'-namespace','MarkdownModel'],rustEnv);
 await run('compile-scanner','lean',[...flags,'--root='+source,'-o',source+'/Scanner.olean',source+'/Scanner.lean']);assert(fs.existsSync(source+'/Scanner.olean'));
 fs.writeFileSync(source+'/Width.lean','def main : IO Unit := IO.println System.Platform.numBits\n');
 const width=(await run('runtime-width','lean',['-DwarningAsError=true','--run',source+'/Width.lean'])).stdout.trim();assert.equal(width,'64');
 const llbc=fs.readFileSync(source+'/scanner.llbc'),lean=fs.readFileSync(source+'/Scanner.lean'),doc=JSON.parse(llbc),targets=doc.translated.target_information;
 assert.equal(targets.length,1);assert.equal(targets[0].value.target_pointer_size,8);assert.equal(doc.has_errors,false);
 const header={version:1,module_name:'Scanner',target_key:targets[0].key,pointer_bytes:8,lean_pointer_bits:Number(width),llbc_sha256:hash(source+'/scanner.llbc'),llbc_bytes:llbc.length,lean_sha256:hash(source+'/Scanner.lean'),lean_bytes:lean.length};
 fs.writeFileSync(source+'/source-target.json',JSON.stringify(header));report.header=header;
 await run('export-scanner','lean',['-DwarningAsError=true','--run',root+'/proof/RunAeneasScalar.lean','Scanner','MarkdownModel.scan',source+'/unit.json',source+'/Artifact.lean','unit.json','--closed-calls','--source-target64',source+'/source-target.json',source+'/scanner.llbc',source+'/Scanner.lean']);
 const json=JSON.parse(fs.readFileSync(source+'/unit.json'));assert.deepEqual(json.functions.map(f=>f.name),['MarkdownModel.scan','MarkdownModel.scan_loop']);
 report.certificateSha256=hash(source+'/Artifact.lean');report.jsonSha256=hash(source+'/unit.json');save();
 report.beforeWholeMemory=memoryHeadroom();save();
 // Select once from measured aggregate availability. No retry or smaller-check substitution.
 const available=report.beforeWholeMemory.effectiveAvailableMiB;
 const selected=available!==null&&available>=6912?6144:available!==null&&available>=5888?5120:null;
 if(selected===null){report.safeFailure='insufficient-headroom';throw Error('insufficient diagnostic headroom');}
 const wholeFlags=flags.map(arg=>arg==='-M4096'?'-M'+selected:arg);
 report.wholeMemoryMiB=selected;report.wholeFlags=wholeFlags;save();
 requireClosedCompletion(await invoke('whole-scanner-positive','lean',[...wholeFlags,source+'/Artifact.lean']),fs.readFileSync(source+'/Artifact.lean','utf8'),'Focused actual Linux scanner source/header/bytes',2);
 report.complete=true;save();writeSafe('completed');
}catch(error){report.failure=String(error);report.complete=false;save();writeSafe();process.exitCode=1;}
