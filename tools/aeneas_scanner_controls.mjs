// Actual-input profile/refusal mutations. Hashes bind bytes operationally;
// none of these tests proves extraction or a kernel pointer-width hypothesis.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {requireLeanRejection} from './lean_rejection.mjs';
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
export function profileCases() {
  const width='Aeneas pointer admission requires explicit matching 64-bit source and Lean widths';
  const identity='Aeneas source target identity/width mismatch';
  const bytes='Aeneas source artifact byte binding mismatch';
  const changeLLBC=(document,manifest,mutate)=>{
    const source=JSON.parse(manifest.source_artifacts.llbc);mutate(source);
    const value=JSON.stringify(source);manifest.source_artifacts.llbc=value;
    document.source_target.llbc_bytes=Buffer.byteLength(value);document.source_target.llbc_sha256=sha(value);
  };
  return [
    ['missing-header','pointer-aware Aeneas requires source_target',d=>{delete d.source_target;}],
    ['null-header','malformed Aeneas source_target',d=>{d.source_target=null;}],
    ['missing-artifacts','pointer-aware Aeneas requires source_artifacts',(_d,m)=>{delete m.source_artifacts;}],
    ['null-artifacts','unit manifest:',(_d,m)=>{m.source_artifacts=null;}],
    ['rust32-on-lean64',width,d=>{d.source_target.pointer_bytes=4;}],
    ['lean32-on-rust64',width,d=>{d.source_target.lean_pointer_bits=32;}],
    ['source-version',width,d=>{d.source_target.version=2;}],
    ['module-mismatch','Aeneas source module identity mismatch',(_d,m)=>{m.source_artifacts.module_name='Foreign';}],
    ['lean-bytes',bytes,(_d,m)=>{m.source_artifacts.lean_module+='\n';}],
    ['llbc-bytes',bytes,(_d,m)=>{m.source_artifacts.llbc+='\n';}],
    ['lean-hash',bytes,d=>{d.source_target.lean_sha256='0'.repeat(64);}],
    ['llbc-hash',bytes,d=>{d.source_target.llbc_sha256='0'.repeat(64);}],
    ['target-identity',identity,d=>{d.source_target.target_key='different-target';}],
    ['source-target32',identity,(d,m)=>changeLLBC(d,m,s=>{s.translated.target_information[0].value.target_pointer_size=4;})],
    ['missing-target','shared LLBC requires exactly one explicit target',(d,m)=>changeLLBC(d,m,s=>{delete s.translated.target_information;})],
    ['multiple-targets','shared LLBC requires exactly one explicit target',(d,m)=>changeLLBC(d,m,s=>{s.translated.target_information.push(structuredClone(s.translated.target_information[0]));})],
    ['invalid-pointer-size','shared LLBC supports only 4/8-byte target pointers',(d,m)=>changeLLBC(d,m,s=>{s.translated.target_information[0].value.target_pointer_size=3;})],
    ['missing-source-error-status','unexpected Aeneas source artifact Charon format',(d,m)=>changeLLBC(d,m,s=>{delete s.has_errors;})],
    ['source-errors','unexpected Aeneas source artifact Charon format',(d,m)=>changeLLBC(d,m,s=>{s.has_errors=true;})],
    ['charon-version','unexpected Aeneas source artifact Charon format',(d,m)=>changeLLBC(d,m,s=>{s.charon_version='wrong';})],
    ['source-preset','unexpected Aeneas source artifact Charon format',(d,m)=>changeLLBC(d,m,s=>{s.translated.preset='wrong';})],
  ].map(([name,diagnostic,mutate])=>({name,diagnostic,mutate}));
}
export function checkProfileRefusals({out,document,manifest,emitter,invoke}) {
  const controls=profileCases();fs.mkdirSync(out);const rows=[];
  for(const control of controls){
    const directory=path.join(out,control.name);fs.mkdirSync(directory);
    const changed=structuredClone(document),config=structuredClone(manifest);control.mutate(changed,config);
    assert(JSON.stringify(changed)!==JSON.stringify(document)||JSON.stringify(config)!==JSON.stringify(manifest),'no-op profile mutation');
    const input=path.join(directory,'unit.json'),settings=path.join(directory,'manifest.json'),module=path.join(directory,'refused.mjs'),declarations=path.join(directory,'refused.d.mts');
    fs.writeFileSync(input,JSON.stringify(changed));fs.writeFileSync(settings,JSON.stringify(config));
    const absent=()=>{assert(!fs.existsSync(module));assert(!fs.existsSync(declarations));};absent();
    const result=invoke('profile-'+control.name,emitter,['aeneas',input,settings,module]);
    requireLeanRejection(result,'Aeneas scanner '+control.name,'scalar unit refused: '+control.diagnostic);
    assert.equal(result.stdout,'');assert(result.stderr.startsWith('scalar unit refused: '));absent();
    rows.push({name:control.name,status:result.status,signal:result.signal,diagnostic:result.stderr,inputSha256:sha(fs.readFileSync(input)),manifestSha256:sha(fs.readFileSync(settings)),outputsAbsent:true});
    fs.writeFileSync(path.join(out,'report.json'),JSON.stringify({complete:false,rows},null,2));
  }
  fs.writeFileSync(path.join(out,'report.json'),JSON.stringify({complete:true,rows},null,2));return rows;
}
