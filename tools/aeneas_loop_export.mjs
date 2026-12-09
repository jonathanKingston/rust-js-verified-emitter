// Actual extracted source -> certified functional loops -> Core -> Oxc.
// No synthetic JSON or handwritten target adapter is used for the positive path.
import assert from 'node:assert/strict';
import {execFileSync,spawnSync} from 'node:child_process';
import {mkdirSync,readFileSync,writeFileSync,rmSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection} from './lean_rejection.mjs';
import {mutateCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {checkAeneasLoops} from './aeneas_loop_checks.mjs';
const [stage,root]=process.argv.slice(2);
// aeneas_loop_state.mjs freshly extracted and checked this source in this gate.
const source=join(root,'target/aeneas-loop-proof');
const out=join(root,'target/aeneas-loop-export');
rmSync(out,{recursive:true,force:true});mkdirSync(out,{recursive:true});
const env={...process.env,LEAN_PATH:out+':'+source+':'+stage+':'+process.env.LEAN_PATH};
const nativeEnv={...process.env,RUSTUP_TOOLCHAIN:readFileSync(join(root,'rust-toolchain.toml'),'utf8').match(/channel = "([^"]+)"/)[1]};
for(const key of ['DYLD_LIBRARY_PATH','DYLD_FALLBACK_LIBRARY_PATH','LD_LIBRARY_PATH'])delete nativeEnv[key];
const run=(command,args,input,e=env)=>execFileSync(command,args,{cwd:root,env:e,input,encoding:'utf8'});
const doc=join(out,'unit.json'),certificate=join(out,'Artifact.lean');
run('lean',['-DwarningAsError=true','--run',join(root,'proof/ExportAeneasScalar.lean'),'LoopProofSource','LoopProof.rotate,LoopProof.captured',doc,certificate,'unit.json','--closed-calls']);
const proofArgs=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];
const check=()=>run('lean',[...proofArgs,certificate]);
process.stdout.write(check());
const originalJSON=readFileSync(doc,'utf8'),originalCert=readFileSync(certificate,'utf8');
assert.equal(JSON.parse(originalJSON).functions.length,4);
function rejected(){requireLeanRejection(spawnSync('lean',[...proofArgs,certificate],{cwd:root,env,encoding:'utf8'}),'Forged automatic loop source/byte certificate');}
try{
 writeFileSync(doc,originalJSON+' ');rejected();writeFileSync(doc,originalJSON);
 for(const [from,to,jsonFrom,jsonTo] of [
  ['(.cont [(.local 3),(.local 2),(.local 1)])','(.cont [(.local 3),(.local 1),(.local 2)])','["continue",[["local",3],["local",2],["local",1]]]','["continue",[["local",3],["local",1],["local",2]]]'],
  ['(.add (.param 1) (.literal ⟨1, by decide⟩))','(.ret (.param 1))','["add",["param",1],["literal",1]]','["ret",["param",1]]'],
 ]){
  assert(originalJSON.includes(jsonFrom));
  writeFileSync(doc,originalJSON.replaceAll(jsonFrom,jsonTo));
  let forged=mutateCertificate(originalCert,from,to,jsonFrom,jsonTo);
  if(to==='(.ret (.param 1))'){
   // Changing node kind also changes its local encoder law. Re-prove this small
   // forged leaf by definitional equality; parent witnesses remain compositional.
   const updated=forged.replace(/(theorem bytes_chunk\d+ : encode \(\.ret \(\.param 1\)\) = [^\n]* := )by\n  byte_node encode_add_bytes \[[^\n]*\]\n/,'$1by rfl\n');
   assert.notEqual(updated,forged);forged=updated;
  }
  // First prove the forged IR still matches its exact bytes. A stale witness
  // must not count as rejection of the actual-source equivalence obligation.
  const byteOnly=withoutSourceProofs(forged).replace(/^theorem loopStep_eq\d+\b[\s\S]*?^  scalar_finish \[[^\n]*\]\n/gm,'');
  assert(!byteOnly.includes('theorem loopStep_eq'));
  writeFileSync(certificate,byteOnly);check();
  writeFileSync(certificate,forged);rejected();
 }
}finally{writeFileSync(doc,originalJSON);writeFileSync(certificate,originalCert)}
const manifest=join(out,'manifest.json'),module=join(out,'module.mjs');
writeFileSync(manifest,JSON.stringify({roots:['LoopProof.rotate','LoopProof.captured'],exports:[{name:'rotate',function:0},{name:'captured',function:1}],boundary:'checked_rust_scalars'}));
run(join(root,'target/emitter/debug/scalar-unit-emit'),['aeneas',doc,manifest,module]);
const native=join(out,'native');run('rustc',['--edition=2024','-C','overflow-checks=on',join(root,'tools/aeneas_loop_native.rs'),'-o',native],undefined,nativeEnv);
const requests=[];
for(const n of [0,1,2,3,16])for(const a of [0,1,4294967294,4294967295]){
 for(const b of [0,9,4294967295])requests.push([0,n,a,b]);
 requests.push([1,n,a,0]);
}
const expected=run(native,[],requests.map(row=>row.join(' ')).join('\n')+'\n',nativeEnv).trim().split('\n');
const coreInput=requests.map(([id,n,a,b])=>[id,n,a,...(id===0?[b]:[])].join(' ')).join('\n')+'\n';
const core=run(join(root,'target/emitter/debug/scalar-unit-check'),['aeneas',doc,manifest],coreInput).trim().split('\n');
assert.deepEqual(core,expected);
const m=await import(pathToFileURL(module));
checkAeneasLoops(m,requests,expected);
writeFileSync(join(out,'types.mts'),`import * as m from './module.mjs';
const n:number=m.rotate(1,2,3);const unit:void=m.captured(n,7);
// @ts-expect-error u32 inputs use Number.
m.rotate(1n,2,3);
// @ts-expect-error A Unit result is not numeric.
const bad:number=m.captured(0,7);
// @ts-expect-error The extracted loop header remains private.
m.rotate_loop(1,2,3);
void unit;
`);
run('node',[join(root,'node_modules/typescript/bin/tsc'),'--noEmit','--strict','--module','NodeNext',join(out,'types.mts')]);
writeFileSync(join(out,'cases.json'),JSON.stringify({requests,expected}));
console.log(`${requests.length} actual Aeneas loop cases matched native Rust, Core and Oxc; automatic whole-source and byte certificates, coherent forgeries, captured overflow, simultaneous swaps and stack/boundary checks passed.`);
