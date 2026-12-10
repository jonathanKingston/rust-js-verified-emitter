// Fresh Rust -> Aeneas -> source/byte-certified fixed-width IR -> shared Core/Oxc.
// Fixed widths only: the Core pointer profile supplies no Rust target provenance.
import{spawnSync}from'node:child_process';
import{mkdirSync,mkdtempSync,readFileSync,writeFileSync,existsSync,copyFileSync}from'node:fs';
import{join,basename}from'node:path';
import{pathToFileURL}from'node:url';
import{createHash}from'node:crypto';
import assert from'node:assert/strict';
import{runUnsignedRefusal,wrongUnsignedLiteral,forgeUnsignedCast,checkUnsignedWhole,checkUnsignedBytes,checkUnsignedFalseClaim,unsignedRefusals}from'./aeneas_unsigned_controls.mjs';
import{names,requests,checkBoundary}from'./aeneas_unsigned_checks.mjs';
const[stage,root,bundle,...options]=process.argv.slice(2);
assert(stage&&root&&bundle,'usage: aeneas_unsigned.mjs STAGE ROOT BUNDLE [--certificates-only]');
const certificatesOnly=options.includes('--certificates-only');assert(options.every(x=>x==='--certificates-only'));
const outputRoot=join(root,'target/browser-fixtures/aeneas-unsigned');mkdirSync(outputRoot,{recursive:true});
const out=mkdtempSync(join(outputRoot,'run-'));mkdirSync(join(out,'processes'));
const hash=file=>createHash('sha256').update(readFileSync(file)).digest('hex');
const report={scope:'Fresh host fixed-width source cohort; not a benchmark or full gate',complete:false,runDirectory:basename(out),pointerWidthsAdmitted:false,coreProfile:'Bits64 is irrelevant to these fixed U8/U32 operations; no original Rust target-width claim',sourceFunctions:13,positiveByteCertificates:2,syntacticByteMutationRejections:1,coherentSourceForgeriesRejected:1,admissionRefusals:3,nativeCoreOxcCases:0,certificatesOnly,files:{},commands:[]};
const save=()=>writeFileSync(join(out,'report.json'),JSON.stringify(report,null,2)+'\n');save();
const rustEnv={...process.env,RUSTUP_TOOLCHAIN:readFileSync(join(root,'rust-toolchain.toml'),'utf8').match(/channel = "([^"]+)"/)[1]};
for(const key of['DYLD_LIBRARY_PATH','DYLD_FALLBACK_LIBRARY_PATH','LD_LIBRARY_PATH'])delete rustEnv[key];
const leanEnv={...process.env,LEAN_PATH:out+':'+stage+':'+process.env.LEAN_PATH};
const proofArgs=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];report.proofArgs=proofArgs;
function invoke(label,cmd,args,env=process.env,input){
 const file=join(out,'processes',String(report.commands.length).padStart(3,'0')+'-'+label);
 const result=spawnSync(cmd,args,{cwd:root,env,input,encoding:'utf8',maxBuffer:64*1024*1024});
 writeFileSync(file+'.stdout',result.stdout??'');writeFileSync(file+'.stderr',result.stderr??'');
 report.commands.push({label,cmd,args,cwd:root,status:result.status,signal:result.signal,error:result.error?.message??null,stdout:basename(file)+'.stdout',stderr:basename(file)+'.stderr',stdoutSha256:hash(file+'.stdout'),stderrSha256:hash(file+'.stderr')});save();return result;
}
function run(label,cmd,args,env=process.env,input){
 const result=invoke(label,cmd,args,env,input);assert.equal(result.error,undefined,label+': startup failed');assert.equal(result.signal,null,label+': signal');assert.equal(result.status,0,label+': '+result.stdout+result.stderr);return result;
}
try{
 report.inputs=Object.fromEntries(['tools/aeneas_unsigned_fixture.rs','tools/aeneas_unsigned_native.rs','tools/aeneas_unsigned_checks.mjs','tools/aeneas_unsigned_controls.mjs','proof/ExportAeneasScalar.lean','proof/AeneasScalar.lean','proof/AeneasUnsigned.lean'].map(n=>[n,hash(join(root,n))]));save();
 const llbc=join(out,'Unsigned.llbc');
 run('extract-charon',join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',`--dest-file=${llbc}`,'--','--crate-name=aeneas_unsigned_fixture','--crate-type=lib','--edition=2024','-C','overflow-checks=on',join(root,'tools/aeneas_unsigned_fixture.rs')],rustEnv);
 run('extract-aeneas',join(bundle,'aeneas'),['-backend','lean',llbc,'-dest',out,'-namespace','UnsignedSource'],rustEnv);
 run('compile-source','lean',[...proofArgs,`--root=${out}`,'-o',join(out,'Unsigned.olean'),join(out,'Unsigned.lean')],leanEnv);
 assert(existsSync(join(out,'Unsigned.olean')),'Fresh source module missing');
 const doc=join(out,'unit.json'),cert=join(out,'Artifact.lean'),exporter=join(root,'proof/ExportAeneasScalar.lean');
 run('export-source','lean',['-DwarningAsError=true','--run',exporter,'Unsigned',names.map(n=>'UnsignedSource.'+n).join(','),doc,cert,'unit.json','--closed-calls'],leanEnv);
 const originalJSON=readFileSync(doc,'utf8'),originalCert=readFileSync(cert,'utf8');
 const selected=JSON.parse(originalJSON).functions.map(f=>f.name);
 assert.deepEqual([...selected].sort(),[...names,'private_narrow'].map(n=>'UnsignedSource.'+n).sort());assert.equal(selected.length,13);
 const whole=invoke('whole-certificate','lean',[...proofArgs,cert],leanEnv);process.stdout.write(checkUnsignedWhole(whole,originalCert,originalJSON));
 try{
  writeFileSync(doc,wrongUnsignedLiteral(originalJSON));checkUnsignedFalseClaim(invoke('wrong-literal-bytes','lean',[...proofArgs,cert],leanEnv));
  const forged=forgeUnsignedCast(originalCert,originalJSON);writeFileSync(doc,forged.json);writeFileSync(cert,forged.byteOnly);
  const bytes=invoke('coherent-byte-positive','lean',[...proofArgs,cert],leanEnv);process.stdout.write(checkUnsignedBytes(bytes,forged.byteOnly,forged.json));
  writeFileSync(cert,forged.certificate);checkUnsignedFalseClaim(invoke('coherent-source-negative','lean',[...proofArgs,cert],leanEnv));
 }finally{writeFileSync(doc,originalJSON);writeFileSync(cert,originalCert);}
 for(const name of Object.keys(unsignedRefusals)){
  const directory=join(out,name);mkdirSync(directory);const refused=join(directory,'refused.json'),refusedCert=join(directory,'Refused.lean');
  runUnsignedRefusal(name,[refused,refusedCert],()=>invoke(name,'lean',['-DwarningAsError=true','--run',exporter,'Unsigned','UnsignedSource.'+name,refused,refusedCert,'refused.json','--closed-calls'],leanEnv));
 }
 if(!certificatesOnly){
  const manifest=join(out,'manifest.json');writeFileSync(manifest,JSON.stringify({roots:names.map(n=>'UnsignedSource.'+n),exports:names.map((name,functionId)=>({name,function:functionId})),boundary:'checked_rust_scalars'}));
  const emitter=join(root,'target/emitter/debug/scalar-unit-emit'),checker=join(root,'target/emitter/debug/scalar-unit-check'),moduleFile=join(out,'aeneas.mjs');
  report.binaryHashes=Object.fromEntries([emitter,checker].map(n=>[basename(n),hash(n)]));
  run('emit-unit',emitter,['aeneas',doc,manifest,moduleFile]);const module=await import(pathToFileURL(moduleFile));
  const native=join(out,'native');run('compile-native','rustc',['--edition=2024','-C','overflow-checks=on',join(root,'tools/aeneas_unsigned_native.rs'),'-o',native],rustEnv);assert(existsSync(native));
  const input=requests.map(([name,args])=>name+' '+args.join(' ')).join('\n')+'\n';
  const nativeRows=run('native-observations',native,[],rustEnv,input).stdout.trim().split('\n');
  const coreInput=requests.map(([name,args])=>names.indexOf(name)+' '+args.join(' ')).join('\n')+'\n';
  const coreRows=run('core-observations',checker,['aeneas',doc,manifest],process.env,coreInput).stdout.trim().split('\n');
  assert.equal(nativeRows.length,requests.length);assert.equal(coreRows.length,requests.length);
  writeFileSync(join(out,'native-results.json'),JSON.stringify(nativeRows.map(row=>JSON.parse(row))));
  requests.forEach(([name,args],i)=>{const expected=JSON.parse(nativeRows[i]);assert.deepEqual(JSON.parse(coreRows[i]),expected);assert.deepEqual(module[name](...args),expected);});checkBoundary(module,assert);
  report.nativeCoreOxcCases=requests.length;
  writeFileSync(join(out,'types.mts'),`import * as m from './aeneas.mjs'; const b:number=m.narrow(4294967295); const w:number=m.widen(255); const s=m.snapshot(7); const n:number=s.small; void b;void w;void n;\n// @ts-expect-error Byte inputs are Numbers.\nm.byte_identity(1n);\n// @ts-expect-error Private helper is not exported.\nm.private_narrow(1);\n`);
  run('typescript','node',[join(root,'node_modules/typescript/bin/tsc'),'--noEmit','--strict','--module','NodeNext',join(out,'types.mts')]);
 }
 for(const name of['Unsigned.llbc','Unsigned.lean','unit.json','Artifact.lean',...(!certificatesOnly?['aeneas.mjs','aeneas.d.mts','native-results.json']:[])]){const bytes=readFileSync(join(out,name));report.files[name]={bytes:bytes.length,sha256:hash(join(out,name))};}
 report.complete=true;save();
 if(!certificatesOnly){for(const name of['aeneas.mjs','aeneas.d.mts','native-results.json'])copyFileSync(join(out,name),join(outputRoot,name));copyFileSync(join(out,'report.json'),join(outputRoot,'latest-report.json'));}
 console.log(`Fresh Aeneas fixed-width source/byte certificates and refusal/forgery controls passed; ${report.nativeCoreOxcCases} actual Rust/Core/Oxc comparisons (${certificatesOnly?'certificates-only run':'host cohort'}).`);
}catch(error){report.failure=String(error);save();throw error;}
