// Actual-source correctness cohorts. Private native/Core state is separate from
// exported Node/Chrome behavior; no public JS-reference parity claim.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {readFileSync,writeFileSync,mkdirSync,rmSync,copyFileSync,existsSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {names,requests,checkPublic} from './llbc_storage_checks.mjs';
const [stage,root,bundle]=process.argv.slice(2).map(x=>resolve(x));
assert(stage&&root&&bundle,'usage: llbc_storage.mjs STAGE ROOT BUNDLE');
const out=join(root,'target/browser-fixtures/llbc-storage');rmSync(out,{recursive:true,force:true});mkdirSync(out,{recursive:true});
const rustEnv={...process.env,RUSTUP_TOOLCHAIN:readFileSync(join(root,'rust-toolchain.toml'),'utf8').match(/channel = "([^"]+)"/)[1]};
for(const k of['DYLD_LIBRARY_PATH','DYLD_FALLBACK_LIBRARY_PATH','LD_LIBRARY_PATH'])delete rustEnv[k];
function run(command,args,input){const r=spawnSync(command,args,{cwd:root,env:rustEnv,input,encoding:'utf8',maxBuffer:16*1024*1024});assert.equal(r.error,undefined);assert.equal(r.signal,null);assert.equal(r.status,0,`${command}: ${r.stdout}\n${r.stderr}`);return r.stdout;}
const llbc=join(out,'source.llbc'),manifest=join(out,'manifest.json'),moduleFile=join(out,'storage.mjs'),legacyFile=join(out,'legacy.mjs');
const target=process.env.STORAGE_CARGO_TARGET_DIR||join(root,'target/emitter'),emit=join(target,'debug/scalar-unit-emit'),checker=join(target,'debug/scalar-unit-check');
run('cargo',['build','--locked','--manifest-path',join(root,'emitter/Cargo.toml'),'--target-dir',target,'--bins','--example','llbc-storage-state']);
run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',`--dest-file=${llbc}`,'--','--crate-name=llbc_storage_fixture','--crate-type=lib','--edition=2024','-C','overflow-checks=on',join(root,'tools/llbc_storage_fixture.rs')]);
writeFileSync(manifest,JSON.stringify({roots:names,exports:names.map((name,functionId)=>({name,function:functionId})),boundary:'checked_rust_scalars'}));run(emit,['llbc',llbc,manifest,moduleFile]);
const bindings=join(out,'legacy-bindings.json');writeFileSync(bindings,JSON.stringify({owned_collections:true,readable_locals:true,export_only:names}));
copyFileSync(existsSync(join(stage,'dist/scalar.mjs'))?join(stage,'dist/scalar.mjs'):join(root,'dist/scalar.mjs'),join(out,'scalar.mjs'));
run(join(target,'debug/llbc-emit-js'),[llbc,legacyFile,bindings]);
const native=join(out,'native');run('rustc',['--edition=2024','-C','overflow-checks=on',join(root,'tools/llbc_storage_native.rs'),'-o',native]);
const rows=requests();const nativeRows=run(native,[],rows.map(r=>[r.name,...r.native].join(' ')).join('\n')+'\n').trim().split('\n');
const coreRows=run(checker,['llbc',llbc,manifest],rows.map(r=>[names.indexOf(r.name),...r.args].join(' ')).join('\n')+'\n').trim().split('\n');
assert.equal(nativeRows.length,rows.length);assert.equal(coreRows.length,rows.length);
rows.forEach((r,i)=>{r.expected=nativeRows[i]==='panic'?'panic':JSON.parse(nativeRows[i]);assert.deepEqual(coreRows[i]==='panic'?'panic':JSON.parse(coreRows[i]),r.expected);});
checkPublic(await import(pathToFileURL(moduleFile)),rows);checkPublic(await import(pathToFileURL(legacyFile)),rows);
let privateStateCases=0;
for(const when of['before','after']){
 const privateManifest=join(out,`state-${when}.json`);writeFileSync(privateManifest,JSON.stringify({roots:['ordered_'+when],exports:[{name:'run',function:0}],boundary:'checked_rust_scalars'}));
 const input=[];for(const first of[0,1,7,9,2147483647,2147483648,4294967294,4294967295])for(const second of[0,1,4294967294,4294967295])for(const enabled of[false,true])for(const amount of[0,1,2,4294967295])input.push([first,second,enabled,amount].join(' '));
 const expected=run(native,[],input.map(r=>'state_'+when+' '+r).join('\n')+'\n').trim().split('\n').map(JSON.parse);
 const actual=run(join(target,'debug/examples/llbc-storage-state'),[llbc,privateManifest],input.join('\n')+'\n').trim().split('\n').map(JSON.parse);
 assert.equal(actual.length,input.length);assert.deepEqual(actual,expected);privateStateCases+=actual.length;
 writeFileSync(join(out,`private-${when}.json`),JSON.stringify(actual));
}
writeFileSync(join(out,'public-results.json'),JSON.stringify(rows));
const source=JSON.parse(readFileSync(llbc,'utf8'));
const selected=(data,name)=>{const matches=data.translated.fun_decls.filter(f=>f?.item_meta.name.at(-1)?.Ident?.[0]===name);assert.equal(matches.length,1);return matches[0];};
const walk=(v,fn)=>{if(v&&typeof v==='object'){fn(v);Object.values(v).forEach(x=>walk(x,fn));}};
let refusals=0;
for(const [name,mutate,diagnostic] of[
 ['missing-metadata',s=>{let done=false;walk(selected(s,'shared_then_mutate').body,x=>{if(!done&&x.Ref?.ptr_metadata){delete x.Ref.ptr_metadata;done=true;}});assert(done);},/pointer metadata/],
 ['public-reference',s=>{selected(s,'shared_then_mutate').signature.inputs[0]=selected(s,'observe').signature.inputs[0];},/public|signature\/local/],
 ['missing-return',s=>{const b=selected(s,'shared_then_mutate').body.Structured.body;b.statements=b.statements.filter(s=>s.kind!=='Return');},/requires return/],
 ['observable-unwind',s=>{let done=false;walk(selected(s,'methods').body,x=>{if(!done&&x.Call){x.Call.on_unwind.statements.unshift({kind:'UndefinedBehavior'});done=true;}});assert(done);},/unwind effects/],
]){
 const altered=structuredClone(source);mutate(altered);const input=join(out,`refused-${name}.llbc`),output=join(out,`refused-${name}.mjs`);writeFileSync(input,JSON.stringify(altered));
 const r=spawnSync(emit,['llbc',input,manifest,output],{cwd:root,env:rustEnv,encoding:'utf8'});assert.equal(r.error,undefined);assert.equal(r.signal,null);assert.equal(r.status,1);assert.doesNotMatch(r.stdout+r.stderr,/out of memory|memory limit|stack overflow|timed out|SIGKILL/i);assert.match(r.stdout+r.stderr,diagnostic);assert.equal(existsSync(output),false);assert.equal(existsSync(output.replace(/\.mjs$/,'.d.mts')),false);refusals++;
}
writeFileSync(join(out,'types.mts'),`import * as m from './storage.mjs';const v=m.methods(1,2,true);const n:number=v.after;void n;\n// @ts-expect-error private references are not exported\nm.write_before({first:1,second:2,enabled:true},1);\n// @ts-expect-error primitive boolean boundary\nm.shared_then_mutate(1,1);\n`);
run('node',[join(root,'node_modules/typescript/bin/tsc'),'--noEmit','--strict','--module','NodeNext',join(out,'types.mts')]);
const files={};for(const file of['source.llbc','storage.mjs','storage.d.mts','public-results.json','private-before.json','private-after.json'])files[file]=createHash('sha256').update(readFileSync(join(out,file))).digest('hex');
writeFileSync(join(out,'report.json'),JSON.stringify({source:'actual freshly extracted host Rust',publicNativeCoreOxcLegacyCases:rows.length,publicBoundaryCases:rows.filter(r=>r.cohort==='boundary').length,publicSeededCases:rows.filter(r=>r.cohort==='seeded').length,privateNativeCoreStateCases:privateStateCases,publicJavaScriptHeapOnFailure:false,admissionRefusals:refusals,proof:'separate abstract conditional model; no actual source/byte preservation certificate',files},null,2)+'\n');
console.log(`${rows.length} fresh LLBC public observations matched native/Core/Oxc/legacy; separately ${privateStateCases} private native/Core state observations and ${refusals} admission refusals passed.`);
