#!/usr/bin/env node
// Prepared fresh-source harness. Only a successful wired compile-path run is
// source validation; retained schema module tests are separate evidence.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {arrayFunctions,arrayCases,checkLlbcArrays} from './llbc_array_assertions.mjs';
import {checkArrayRefusals} from './llbc_array_refusals.mjs';
const root=fileURLToPath(new URL('..',import.meta.url));
const args=process.argv.slice(2);const bundle=args.shift();
if (!bundle) throw Error('usage: node tools/verify_llbc_arrays.mjs BUNDLE [--target-dir DIR] [--output-dir DIR]');
let targetDir=path.join(root,'target/lint'),outputDir=path.join(root,'target/llbc-array-source');
while(args.length){const flag=args.shift();if(flag==='--target-dir')targetDir=path.resolve(args.shift());else if(flag==='--output-dir')outputDir=path.resolve(args.shift());else throw Error('unknown flag '+flag)}
const publishDir=outputDir;
fs.mkdirSync(publishDir,{recursive:true});
// Preserve every attempt; publish stable browser modules only after both pass.
outputDir=fs.mkdtempSync(path.join(publishDir,'run-'));
function run(command,input){const r=spawnSync(command[0],command.slice(1),{cwd:root,input,encoding:'utf8',maxBuffer:32*1024*1024});if(r.error||r.status!==0)throw Error(command.join(' ')+'\n'+(r.error||'')+r.stdout+r.stderr);return r.stdout}
const targets=run(['rustup','target','list','--installed']).trim().split('\n');
assert(targets.includes('wasm32-unknown-unknown'),'genuine pinned wasm32 target required; no synthetic/native32 fallback');
run(['cargo','build','--locked','--manifest-path','emitter/Cargo.toml','--target-dir',targetDir,'--bin','scalar-unit-emit','--bin','scalar-unit-check']);
const source=path.join(root,'tools/fixtures/llbc_arrays.rs');const names=Object.keys(arrayFunctions);
const driver=path.join(outputDir,'native.rs');
fs.writeFileSync(driver,`#[path=${JSON.stringify(source)}]mod fixture; use std::io::{self,BufRead};fn main(){std::panic::set_hook(Box::new(|_|{}));for line in io::stdin().lock().lines(){let line=line.unwrap();let w:Vec<_>=line.split_whitespace().collect();let result=std::panic::catch_unwind(||match w[0]{${Object.entries(arrayFunctions).map(([name,kinds])=>`${JSON.stringify(name)}=>fixture::${name}(${kinds.map((kind,n)=>`w[${n+1}].parse::<${kind}>().unwrap()`).join(',')}).to_string(),`).join('')}_=>panic!("unknown case")});println!("{}",result.unwrap_or_else(|_|"panic".into()));}}`);
const native=path.join(outputDir,'native');run(['rustc','--edition=2024','-C','overflow-checks=on',driver,'-o',native]);
const wasmSource=path.join(outputDir,'wasm.rs');
fs.writeFileSync(wasmSource,`#[path=${JSON.stringify(source)}]mod fixture;\n`+Object.entries(arrayFunctions).map(([name,kinds])=>`#[unsafe(no_mangle)]pub extern "C" fn ${name}(${kinds.map((kind,n)=>`v${n}:${kind}`).join(',')})->u32{fixture::${name}(${kinds.map((_,n)=>`v${n}`).join(',')}) as u32}`).join('\n'));
const wasmFile=path.join(outputDir,'control32.wasm');run(['rustc','--edition=2024','--target=wasm32-unknown-unknown','--crate-type=cdylib','-C','overflow-checks=on',wasmSource,'-o',wasmFile]);
const wasm=(await WebAssembly.instantiate(fs.readFileSync(wasmFile),{})).instance.exports;
const reports=[];
for(const [label,target] of [['host',null],['wasm32','wasm32-unknown-unknown']]){
 const llbc=path.join(outputDir,label+'.llbc');const command=[path.join(bundle,'charon'),'rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast','--dest-file='+llbc,'--','--crate-type=lib','--crate-name=llbc_array_fixture','--edition=2024','-C','overflow-checks=on'];if(target)command.push('--target='+target);run([...command,source]);
 const extracted=JSON.parse(fs.readFileSync(llbc,'utf8'));assert.equal(extracted.charon_version,'0.1.336');assert.equal(extracted.has_errors,false);assert.equal(extracted.translated.target_information.length,1);const info=extracted.translated.target_information[0];const bits=info.value.target_pointer_size*8;assert.equal(bits,target?32:64,'actual target profile');
 const manifest=path.join(outputDir,label+'.json');fs.writeFileSync(manifest,JSON.stringify({roots:names,exports:names.map((name,functionId)=>({name,function:functionId})),boundary:'checked_rust_scalars'}));const module=path.join(outputDir,label+'.mjs');run([path.join(targetDir,'debug/scalar-unit-emit'),'llbc',llbc,manifest,module]);
 const rows=arrayCases(bits),expected=rows.map(row=>row.expected);
 const core=run([path.join(targetDir,'debug/scalar-unit-check'),'llbc',llbc,manifest],rows.map(row=>[names.indexOf(row.name),...row.args].join(' ')).join('\n')+'\n').trim().split('\n');assert.deepEqual(core,expected,'Core vs source oracle');
 if(!target){const control=run([native],rows.map(row=>[row.name,...row.args].join(' ')).join('\n')+'\n').trim().split('\n');assert.deepEqual(control,expected,'native host64 Rust vs Core')}
 const m=await import(pathToFileURL(module));
 for(const row of rows){const parameters=row.args.map((s,n)=>row.kinds[n]==='usize'&&bits===64&&BigInt(s)>9007199254740991n?BigInt(s):Number(s));let actual;try{actual=String(m[row.name](...parameters))}catch(e){assert.equal(e.constructor,Error);assert.equal(e.message,'Rust panic');actual='panic'}assert.equal(actual,row.expected,row.name+' '+row.args);
  if(target){let control;try{control=String(wasm[row.name](...row.args.map(Number))>>>0)}catch(e){assert(e instanceof WebAssembly.RuntimeError);control='panic'}assert.equal(control,row.expected,'actual wasm32 '+row.name+' '+row.args)}
 }
 checkLlbcArrays(m,bits);
 fs.writeFileSync(path.join(outputDir,label+'-positive.json'),JSON.stringify({profile:bits,target:info.key,cases:rows.length,control:target?'genuine Rust wasm32':'native host64 Rust',status:'positive comparisons passed; negative mutations follow'},null,2)+'\n');
 const refusals=checkArrayRefusals({emitter:path.join(targetDir,'debug/scalar-unit-emit'),extracted,manifest,outputDir,label});
 reports.push({refusals,profile:bits,target:info.key,cases:rows.length,control:target?'genuine Rust wasm32':'native host64 Rust',llbc,module,sourceHash:createHash('sha256').update(fs.readFileSync(source)).digest('hex'),llbcHash:createHash('sha256').update(fs.readFileSync(llbc)).digest('hex'),moduleHash:createHash('sha256').update(fs.readFileSync(module)).digest('hex')});
}
fs.writeFileSync(path.join(outputDir,'report.json'),JSON.stringify({reports,limits:'behavioral source evidence only; actual decoder/intrinsic/borrow/TypeFact/native JS/Oxc bridges remain open'},null,2)+'\n');for(const report of reports){fs.copyFileSync(report.module,path.join(publishDir,path.basename(report.module)));const declaration=report.module.replace(/\.mjs$/,'.d.mts');fs.copyFileSync(declaration,path.join(publishDir,path.basename(declaration)));}
fs.copyFileSync(path.join(outputDir,'report.json'),path.join(publishDir,'latest-report.json'));
console.log(JSON.stringify({artifacts:outputDir,reports},null,2));
