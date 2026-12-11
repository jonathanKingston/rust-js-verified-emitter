// Actual unchanged TodoMVC constructor acceptance. This is not a handwritten app replacement.
import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {requireProcessSuccess,requireLeanSuccess,requireKernelFalseClaim} from './lean_rejection.mjs';
import {requireEnumCompletion,requireEnumRefusal} from './aeneas_enum_checks.mjs';
import {mutateProgramCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
const [stage,root,bundle,emitter,checker,...extra]=process.argv.slice(2);
assert(stage&&root&&bundle&&emitter&&checker&&extra.length===0,'usage: aeneas_todo_constructor.mjs STAGE ROOT BUNDLE EMITTER CHECKER');
const outputRoot=path.join(root,'target/browser-fixtures/aeneas-todo-constructor');
fs.mkdirSync(outputRoot,{recursive:true});
const out=fs.mkdtempSync(path.join(outputRoot,'run-'));
const flags=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];
const env={...process.env,LEAN_PATH:out+':'+stage+':'+process.env.LEAN_PATH};
const sha=p=>createHash('sha256').update(fs.readFileSync(p)).digest('hex');
const commands=[];
const report={complete:false,scope:'Actual unchanged TodoMVC new_model constructor only; not application or frontend-to-JS preservation',todoSource:sha(root+'/src/todo.rs')};
function save(){fs.writeFileSync(out+'/report.json',JSON.stringify({...report,commands},null,2)+'\n');}
function invoke(label,cmd,args,input){
 const r=spawnSync(cmd,args,{cwd:root,env,input,encoding:'utf8',maxBuffer:64*1024*1024});
 for(const s of ['stdout','stderr'])fs.writeFileSync(out+'/'+label+'.'+s,r[s]??'');
 commands.push({label,argv:[cmd,...args],status:r.status,signal:r.signal,error:r.error?.message??null});save();return r;
}
function run(...args){const r=invoke(...args);requireProcessSuccess(r,args[0]);return r;}
save();
for(const name of ['AeneasScalar','AeneasCalls','AeneasEncoding','AeneasScalarTactics','ExportAeneasScalar'])assert(fs.existsSync(stage+'/'+name+'.olean'),'missing current dependency '+name);
const llbc=out+'/Todo.llbc',source=out+'/Todo.lean';
run('charon',bundle+'/charon',['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast','--dest-file='+llbc,'--','--crate-name=todo','--crate-type=lib','--edition=2024','-C','overflow-checks=on',root+'/src/todo.rs']);
run('aeneas',bundle+'/aeneas',['-backend','lean',llbc,'-dest',out,'-namespace','TodoCoreModel']);
run('source','lean',[...flags,'--root='+out,'-o',out+'/Todo.olean',source]);
assert(fs.existsSync(out+'/Todo.olean'));
fs.writeFileSync(out+'/SourceCompletion.lean','import Todo\n#print axioms TodoCoreModel.new_model\nrun_cmd Lean.logInfo "TODO CONSTRUCTOR SOURCE COMPLETE"\n');
requireLeanSuccess(invoke('source-completion','lean',[...flags,'--root='+out,'-o',out+'/SourceCompletion.olean',out+'/SourceCompletion.lean']),'Actual Todo constructor source','TODO CONSTRUCTOR SOURCE COMPLETE');
assert(fs.existsSync(out+'/SourceCompletion.olean'));
const doc=out+'/unit.json',cert=out+'/Artifact.lean';
run('export','lean',['-DwarningAsError=true','--run',root+'/proof/RunAeneasScalar.lean','Todo','TodoCoreModel.new_model',doc,cert,'unit.json','--closed-calls']);
const originalJSON=fs.readFileSync(doc,'utf8'),originalCert=fs.readFileSync(cert,'utf8'),json=JSON.parse(originalJSON);
assert.deepEqual(json.functions.map(f=>f.name),['TodoCoreModel.new_model']);
assert.deepEqual(json.enums,[{name:'TodoCoreModel.Filter',discriminants:[0,1,2]}]);
assert.deepEqual(json.records[0].fields.map(f=>[f.name,f.ty]),[['tasks',{vector:{record:1}}],['next_id','u32'],['filter',{enum:0}]]);
assert.equal(json.records[1].name,'TodoCoreModel.Task');
assert.deepEqual(json.functions[0].body,['ret',['record',0,[['vector_empty',{record:1}],['literal',1],['enum_literal',0,0]]]]);
requireEnumCompletion(invoke('whole','lean',[...flags,cert]),originalCert,json,'Todo constructor source/observations/bytes');
const forged=mutateProgramCertificate(originalCert,0,'(.enumLiteral 0 ⟨0, by decide⟩)','(.enumLiteral 0 ⟨1, by decide⟩)','["enum_literal",0,0]','["enum_literal",0,1]');
const changed=structuredClone(json);changed.functions[0].body[1][2][2][2]=1;
// Demonstrate the changed program is well typed before asking the kernel to reject its source claim.
const prefix=forged.slice(0,forged.indexOf('theorem source_eq0'))+'run_cmd Lean.logInfo "TODO TYPED ENUM PREFIX COMPLETE"\nend AeneasCallsArtifact\n';
fs.writeFileSync(out+'/TypedPrefix.lean',prefix);
requireLeanSuccess(invoke('typed-prefix','lean',[...flags,'--root='+out,'-o',out+'/TypedPrefix.olean',out+'/TypedPrefix.lean']),'Typed constructor mutation','TODO TYPED ENUM PREFIX COMPLETE');
assert(fs.existsSync(out+'/TypedPrefix.olean'));
try{
 fs.writeFileSync(doc,JSON.stringify(changed));
 requireKernelFalseClaim(invoke('stale-bytes','lean',[...flags,cert]),'Stale constructor bytes');
 const byteOnly=withoutSourceProofs(forged);fs.writeFileSync(cert,byteOnly);
 requireEnumCompletion(invoke('coherent-bytes','lean',[...flags,cert]),byteOnly,changed,'Coherent enum bytes with all observation facts','callee-only');
 fs.writeFileSync(cert,forged);
 requireKernelFalseClaim(invoke('wrong-constructor-source','lean',[...flags,cert]),'Changed Filter constructor source claim');
 // A wrong typed observation also fails independently of program/source claims.
 const observation='encodeEnum0 _root_.TodoCoreModel.Filter.All = Value.enumeration 0 (U32.ofNatCore 0 (by decide))';
 assert.equal(originalCert.split(observation).length,2,'unique actual constructor observation');
 fs.writeFileSync(doc,originalJSON);fs.writeFileSync(cert,originalCert.replace(observation,observation.replace('ofNatCore 0','ofNatCore 1')));
 requireKernelFalseClaim(invoke('wrong-observer','lean',[...flags,cert]),'Wrong typed constructor observation');
}finally{fs.writeFileSync(doc,originalJSON);fs.writeFileSync(cert,originalCert);}
requireEnumCompletion(invoke('restored','lean',[...flags,cert]),originalCert,json,'Restored actual Todo constructor');
const manifest=out+'/manifest.json',moduleFile=out+'/new-model.mjs';
fs.writeFileSync(manifest,JSON.stringify({roots:['TodoCoreModel.new_model'],exports:[{name:'new_model',function:0}],boundary:'checked_rust_scalars'}));
run('emit',emitter,['aeneas',doc,manifest,moduleFile]);
const native=out+'/native';run('native-build','rustc',['--edition=2024','-C','overflow-checks=on',root+'/tools/aeneas_todo_constructor_native.rs','-o',native]);
const nativeValue=JSON.parse(run('native',native,[]).stdout);
const coreValue=JSON.parse(run('core',checker,['aeneas',doc,manifest],'0\n').stdout);
const module=await import(pathToFileURL(moduleFile));assert.deepEqual(nativeValue,{tasks:[],next_id:1,filter:0});assert.deepEqual(coreValue,nativeValue);assert.deepEqual(module.new_model(),nativeValue);
const detached=module.new_model();detached.tasks.push({id:99,done:true,title:'test-only mutation'});detached.filter=2;detached.next_id=99;assert.deepEqual(module.new_model(),nativeValue);
fs.writeFileSync(out+'/types.mts','import {new_model} from "./new-model.mjs";\nconst model: {tasks:ReadonlyArray<{id:number;done:boolean;title:string}>;next_id:number;filter:number} = new_model();\n// @ts-expect-error typed task elements cannot become scalar numbers\nconst wrong: ReadonlyArray<number> = new_model().tasks;\n// @ts-expect-error source has no arguments\nnew_model(1);\n');
run('typescript','node',[root+'/node_modules/typescript/bin/tsc','--strict','--noEmit','--target','es2022','--module','nodenext',out+'/types.mts']);
// Independent nonordinal Rust constructors are causal controls, not a substitute TodoMVC app.
const fixtureDir=out+'/nonordinal';fs.mkdirSync(fixtureDir);
run('enum-charon',bundle+'/charon',['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast','--dest-file='+fixtureDir+'/Enums.llbc','--','--crate-name=enums','--crate-type=lib','--edition=2024','-C','overflow-checks=on',root+'/tools/fixtures/aeneas-enum-constructor.rs']);
run('enum-aeneas',bundle+'/aeneas',['-backend','lean',fixtureDir+'/Enums.llbc','-dest',out,'-namespace','EnumSource']);
run('enum-source','lean',[...flags,'--root='+out,'-o',out+'/Enums.olean',out+'/Enums.lean']);assert(fs.existsSync(out+'/Enums.olean'));
const enumNames=['first','middle','last','record','select'];
fs.writeFileSync(out+'/EnumSourceCompletion.lean','import Enums\n'+enumNames.map(name=>'#print axioms EnumSource.'+name+'\n').join('')+'run_cmd Lean.logInfo "NONORDINAL ENUM SOURCE COMPLETE"\n');
requireLeanSuccess(invoke('enum-source-completion','lean',[...flags,'--root='+out,'-o',out+'/EnumSourceCompletion.olean',out+'/EnumSourceCompletion.lean']),'Nonordinal source completion','NONORDINAL ENUM SOURCE COMPLETE');assert(fs.existsSync(out+'/EnumSourceCompletion.olean'));
const enumDoc=out+'/enum.json',enumCert=out+'/EnumArtifact.lean';
run('enum-export','lean',['-DwarningAsError=true','--run',root+'/proof/RunAeneasScalar.lean','Enums',enumNames.map(name=>'EnumSource.'+name).join(','),enumDoc,enumCert,'enum.json','--closed-calls']);
const enumJSON=JSON.parse(fs.readFileSync(enumDoc,'utf8')),enumCertificate=fs.readFileSync(enumCert,'utf8');
assert.deepEqual(enumJSON.enums,[{name:'EnumSource.Mode',discriminants:[7,42,4294967295]}]);assert.deepEqual(enumJSON.functions.map(f=>f.name),enumNames.map(n=>'EnumSource.'+n));
requireEnumCompletion(invoke('enum-whole','lean',[...flags,enumCert]),enumCertificate,enumJSON,'Actual nonordinal Rust enum source');
for(const [name,reason]of [['record_parameter','parameters'],['payload','observer']]){
 const d=out+'/'+name+'.json',c=out+'/'+name+'.lean';assert(!fs.existsSync(d)&&!fs.existsSync(c),'fresh paired refusal outputs');
 requireEnumRefusal(name,reason,[d,c],()=>invoke('enum-refusal-'+name,'lean',['-DwarningAsError=true','--run',root+'/proof/RunAeneasScalar.lean','Enums','EnumSource.'+name,d,c,name+'.json','--closed-calls']));
}
const enumManifest=out+'/enum-manifest.json';fs.writeFileSync(enumManifest,JSON.stringify({roots:enumNames.map(n=>'EnumSource.'+n),exports:enumNames.map((name,functionId)=>({name,function:functionId})),boundary:'checked_rust_scalars'}));
run('enum-emit',emitter,['aeneas',enumDoc,enumManifest,out+'/enum.mjs']);
run('enum-native-build','rustc',['--edition=2024','-C','overflow-checks=on',root+'/tools/aeneas_enum_constructor_native.rs','-o',out+'/enum-native']);
const enumNative=run('enum-native',out+'/enum-native',[]).stdout.trim().split('\n').map(JSON.parse);
const enumCore=run('enum-core',checker,['aeneas',enumDoc,enumManifest],'0\n1\n2\n3\n4 false\n4 true\n').stdout.trim().split('\n').map(JSON.parse);
const enumModule=await import(pathToFileURL(out+'/enum.mjs'));const enumJS=[enumModule.first(),enumModule.middle(),enumModule.last(),enumModule.record(),enumModule.select(false),enumModule.select(true)];
assert.deepEqual(enumNative,[7,42,4294967295,{mode:42,count:9},4294967295,7]);assert.deepEqual(enumCore,enumNative);assert.deepEqual(enumJS,enumNative);
for(const bad of [0,1,'true',null,undefined,{},[],1n])assert.throws(()=>enumModule.select(bad),TypeError);
Object.assign(report,{nonordinalFixture:{fixture:sha(root+'/tools/fixtures/aeneas-enum-constructor.rs'),llbc:sha(fixtureDir+'/Enums.llbc'),lean:sha(out+'/Enums.lean'),json:sha(enumDoc),certificate:sha(enumCert),module:sha(out+'/enum.mjs'),declarations:sha(out+'/enum.d.mts'),wholeLedgers:14,nativeCoreOxcCases:6,noncoercionCases:8,strictAdmissionRefusals:2}});
Object.assign(report,{complete:true,wholeLedgers:6,coherentByteLedgers:5,nativeCoreOxcCases:1,detachedReturnControls:1,actualTagMapping:[0,1,2],inputs:{llbc:sha(llbc),lean:sha(source),model:sha(root+'/proof/AeneasScalar.lean'),exporter:sha(root+'/proof/ExportAeneasScalar.lean'),driver:sha(root+'/tools/aeneas_todo_constructor.mjs'),models:Object.fromEntries(['AeneasSourceTarget','AeneasScalar','AeneasCalls','AeneasEncoding','AeneasScalarTactics','AeneasNominal','AeneasScalarMatcher','AeneasVectorEmpty','ExportAeneasScalar'].map(name=>[name,{source:sha(root+'/proof/'+name+'.lean'),object:sha(stage+'/'+name+'.olean')}])) ,emitter:sha(emitter),checker:sha(checker)},json:sha(doc),certificate:sha(cert),module:sha(moduleFile),declarations:sha(out+'/new-model.d.mts')});save();
fs.writeFileSync(outputRoot+'/latest-report.json',JSON.stringify({...report,commands},null,2)+'\n');
console.log(JSON.stringify({complete:true,scope:report.scope,wholeLedgers:6,coherentByteLedgers:5,json:report.json}));
