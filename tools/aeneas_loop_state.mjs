// Kernel checks against fresh extraction; these adapters are explicitly test-only.
import {execFileSync,spawnSync} from 'node:child_process';
import {mkdirSync,readFileSync,writeFileSync,rmSync} from 'node:fs';
import {join} from 'node:path';
import assert from 'node:assert/strict';
import {requireLoopAdapterRejection} from './aeneas_loop_rejections.mjs';
const [stage,root,bundle]=process.argv.slice(2),out=join(root,'target/aeneas-loop-proof');
rmSync(out,{recursive:true,force:true});mkdirSync(out,{recursive:true});
const nativeEnv={...process.env,RUSTUP_TOOLCHAIN:readFileSync(join(root,'rust-toolchain.toml'),'utf8').match(/channel = "([^"]+)"/)[1]};
for(const key of ['DYLD_LIBRARY_PATH','DYLD_FALLBACK_LIBRARY_PATH','LD_LIBRARY_PATH'])delete nativeEnv[key];
const env={...process.env,LEAN_PATH:out+':'+stage+':'+process.env.LEAN_PATH};
const run=(cmd,args,e=env)=>execFileSync(cmd,args,{cwd:root,env:e,stdio:'inherit'});
const llbc=join(out,'LoopProofSource.llbc');
run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',`--dest-file=${llbc}`,'--','--crate-name=loop_proof_source','--crate-type=lib','--edition=2024','-C','overflow-checks=on',join(root,'tools/aeneas_loop_fixture.rs')],nativeEnv);
run(join(bundle,'aeneas'),['-backend','lean',llbc,'-dest',out,'-namespace','LoopProof'],nativeEnv);
const proofArgs=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];
run('lean',[...proofArgs,`--root=${out}`,'-o',join(out,'LoopProofSource.olean'),join(out,'LoopProofSource.lean')]);
const tests=readFileSync(join(root,'proof/AeneasLoopStateTests.lean'),'utf8'),file=join(out,'Tests.lean');
writeFileSync(file,tests);run('lean',[...proofArgs,file]);
// Breaking the simultaneous swap or deleting the unused checked operation must
// fail actual-source equivalence, with resource failures excluded as evidence.
for(const [kind,from,to] of [['swap','.cont [n1, b, a]','.cont [n1, a, b]'],['unused-effect','let _unused ← value + 1#u32','let _unused := value']]){
 assert.equal(tests.split(from).length,2);const mutated=tests.replace(from,to);assert.notEqual(mutated,tests);writeFileSync(file,mutated);
 requireLoopAdapterRejection(spawnSync('lean',[...proofArgs,file],{cwd:root,env,encoding:'utf8'}),kind,file,mutated);
}
writeFileSync(file,tests);
console.log('Actual Aeneas loop-state proofs passed: simultaneous swaps, captured values, preserved unused overflow and invalid-state refusal; two forged source adapters rejected.');

const resultTests=readFileSync(join(root,'proof/AeneasLoopResultTests.lean'),'utf8');
const resultFile=join(out,'ResultTests.lean');writeFileSync(resultFile,resultTests);
run('lean',[...proofArgs,resultFile]);
for(const [kind,from,to] of [['result','.done (.uint a)','.done (.uint b)'],['decoder','| .uint value => some value','| .uint value => some 0#u32']]){
 assert.equal(resultTests.split(from).length,2);const mutated=resultTests.replace(from,to);assert.notEqual(mutated,resultTests);writeFileSync(resultFile,mutated);
 requireLoopAdapterRejection(spawnSync('lean',[...proofArgs,resultFile],{cwd:root,env,encoding:'utf8'}),kind,resultFile,mutated);
}
writeFileSync(resultFile,resultTests);
console.log('Actual Aeneas loop result encoding, codec roundtrip/soundness and whole-source equality passed; wrong result and broken decoder rejected.');
