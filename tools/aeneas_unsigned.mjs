// Fresh Rust -> Aeneas -> source/byte-certified fixed-width IR -> shared Core/Oxc.
// Requires the shared unsigned declaration/checker admission dependency.
import{execFileSync,spawnSync}from'node:child_process';
import{mkdirSync,readFileSync,writeFileSync,existsSync,rmSync}from'node:fs';
import{join}from'node:path';
import{pathToFileURL}from'node:url';
import{createHash}from'node:crypto';
import assert from'node:assert/strict';
import{requireLeanRejection}from'./lean_rejection.mjs';
import{mutateCertificate,withoutSourceProofs}from'./aeneas_certificate.mjs';
import{names,requests,checkBoundary}from'./aeneas_unsigned_checks.mjs';
const[stage,root,bundle,...options]=process.argv.slice(2);
assert(stage&&root&&bundle,'usage: aeneas_unsigned.mjs STAGE ROOT BUNDLE [--certificates-only]');
const certificatesOnly=options.includes('--certificates-only');assert(options.every(x=>x==='--certificates-only'));
const out=join(root,'target/browser-fixtures/aeneas-unsigned');rmSync(out,{recursive:true,force:true});mkdirSync(out,{recursive:true});
const rustEnv={...process.env,RUSTUP_TOOLCHAIN:readFileSync(join(root,'rust-toolchain.toml'),'utf8').match(/channel = "([^"]+)"/)[1]};
for(const key of['DYLD_LIBRARY_PATH','DYLD_FALLBACK_LIBRARY_PATH','LD_LIBRARY_PATH'])delete rustEnv[key];
const leanEnv={...process.env,LEAN_PATH:out+':'+stage+':'+process.env.LEAN_PATH};
const run=(cmd,args,env=process.env)=>execFileSync(cmd,args,{cwd:root,env,stdio:'inherit'});
const proofArgs=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];
const llbc=join(out,'Unsigned.llbc');
run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',`--dest-file=${llbc}`,'--','--crate-name=aeneas_unsigned_fixture','--crate-type=lib','--edition=2024','-C','overflow-checks=on',join(root,'tools/aeneas_unsigned_fixture.rs')],rustEnv);
run(join(bundle,'aeneas'),['-backend','lean',llbc,'-dest',out,'-namespace','UnsignedSource'],rustEnv);
run('lean',[...proofArgs,`--root=${out}`,'-o',join(out,'Unsigned.olean'),join(out,'Unsigned.lean')],leanEnv);
const doc=join(out,'unit.json'),cert=join(out,'Artifact.lean'),exporter=join(root,'proof/RunAeneasScalar.lean');
run('lean',['-DwarningAsError=true','--run',exporter,'Unsigned',names.map(n=>'UnsignedSource.'+n).join(','),doc,cert,'unit.json','--closed-calls'],leanEnv);
run('lean',[...proofArgs,cert],leanEnv);
const originalJSON=readFileSync(doc,'utf8'),originalCert=readFileSync(cert,'utf8');
assert.equal((originalCert.match(/theorem source_eq\d/g)||[]).length,13);
function rejected(file){const result=spawnSync('lean',[...proofArgs,file],{cwd:root,env:leanEnv,encoding:'utf8'});requireLeanRejection(result,'Forged fixed-width source/byte certificate');}
try{
 assert(originalJSON.includes('["byte_literal",255]'));writeFileSync(doc,originalJSON.replace('["byte_literal",255]','["byte_literal",254]'));rejected(cert);
 // Keep wrong cast's exact bytes coherent before counting source-law rejection.
 assert(originalJSON.includes('["cast","u8",["param",0]]'));assert(originalCert.includes('(.cast .u8 (.param 0))'));
 const forged=mutateCertificate(originalCert,'(.cast .u8 (.param 0))','(.cast .u32 (.param 0))','["cast","u8",["param",0]]','["cast","u32",["param",0]]');
 writeFileSync(doc,originalJSON.replaceAll('["cast","u8",["param",0]]','["cast","u32",["param",0]]'));
 writeFileSync(cert,withoutSourceProofs(forged));run('lean',[...proofArgs,cert],leanEnv);
 writeFileSync(cert,forged);rejected(cert);
}finally{writeFileSync(doc,originalJSON);writeFileSync(cert,originalCert);}
for(const[name,diagnostic]of[['unsupported_add',/checked arithmetic.*u32/],['unsupported_usize',/unsupported.*functional type/],['unsupported_signed',/unsupported.*functional type/]]){
 const refused=join(out,`refused-${name}.json`),refusedCert=join(out,`Refused-${name}.lean`);
 const result=spawnSync('lean',['-DwarningAsError=true','--run',exporter,'Unsigned','UnsignedSource.'+name,refused,refusedCert,'refused.json','--closed-calls'],{cwd:root,env:leanEnv,encoding:'utf8'});
 assert.equal(result.error,undefined);assert.equal(result.signal,null);assert(Number.isInteger(result.status)&&result.status!==0);assert.doesNotMatch(result.stdout+result.stderr,/out of memory|excessive memory|memory limit|maximum (?:number of heartbeats|recursion depth|memory)|stack overflow|interrupted|deterministic timeout/i);assert.match(result.stdout+result.stderr,diagnostic);assert.equal(existsSync(refused),false);assert.equal(existsSync(refusedCert),false);
}
const report={source:'actual fresh host Rust extraction',pointerWidthsAdmitted:false,coreProfile:'existing Bits64; selected signatures and operations are fixed-width only',sourceFunctions:13,positiveByteCertificates:2,syntacticByteMutationRejections:1,coherentSourceForgeriesRejected:1,admissionRefusals:3,nativeCoreOxcCases:0,proofArgs,certificatesOnly,files:{}};
if(!certificatesOnly){
 const manifest=join(out,'manifest.json');writeFileSync(manifest,JSON.stringify({roots:names.map(n=>'UnsignedSource.'+n),exports:names.map((name,functionId)=>({name,function:functionId})),boundary:'checked_rust_scalars'}));
 const emitter=join(root,'target/emitter/debug/scalar-unit-emit'),checker=join(root,'target/emitter/debug/scalar-unit-check'),moduleFile=join(out,'aeneas.mjs');
 run(emitter,['aeneas',doc,manifest,moduleFile]);const module=await import(pathToFileURL(moduleFile));
 const native=join(out,'native');run('rustc',['--edition=2024','-C','overflow-checks=on',join(root,'tools/aeneas_unsigned_native.rs'),'-o',native],rustEnv);
 const input=requests.map(([name,args])=>name+' '+args.join(' ')).join('\n')+'\n';
 const nativeRows=execFileSync(native,[],{input,encoding:'utf8'}).trim().split('\n');
 const coreInput=requests.map(([name,args])=>names.indexOf(name)+' '+args.join(' ')).join('\n')+'\n';
 const coreRows=execFileSync(checker,['aeneas',doc,manifest],{input:coreInput,encoding:'utf8'}).trim().split('\n');
 assert.equal(nativeRows.length,requests.length);assert.equal(coreRows.length,requests.length);
 writeFileSync(join(out,'native-results.json'),JSON.stringify(nativeRows.map(row=>JSON.parse(row))));
 requests.forEach(([name,args],i)=>{const expected=JSON.parse(nativeRows[i]);assert.deepEqual(JSON.parse(coreRows[i]),expected);assert.deepEqual(module[name](...args),expected);});checkBoundary(module,assert);
 report.nativeCoreOxcCases=requests.length;
 writeFileSync(join(out,'types.mts'),`import * as m from './aeneas.mjs'; const b:number=m.narrow(4294967295); const w:number=m.widen(255); const s=m.snapshot(7); const n:number=s.small; void b;void w;void n;\n// @ts-expect-error Byte inputs are Numbers.\nm.byte_identity(1n);\n// @ts-expect-error Private helper is not exported.\nm.private_narrow(1);\n`);
 run('node',[join(root,'node_modules/typescript/bin/tsc'),'--noEmit','--strict','--module','NodeNext',join(out,'types.mts')]);
}
for(const name of['Unsigned.llbc','Unsigned.lean','unit.json','Artifact.lean']){const bytes=readFileSync(join(out,name));report.files[name]={bytes:bytes.length,sha256:createHash('sha256').update(bytes).digest('hex')};}
writeFileSync(join(out,'report.json'),JSON.stringify(report,null,2));
console.log(`Fresh Aeneas fixed-width source/byte certificates and refusal/forgery controls passed; ${report.nativeCoreOxcCases} actual Rust/Core/Oxc comparisons (${certificatesOnly?'certificates-only run':'host cohort'}).`);
