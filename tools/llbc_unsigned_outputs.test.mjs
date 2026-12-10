// Orchestration controls only; fixture module text is not compiler output.
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {freshRunDirectory,requireAbsent,publishProfiles,requireMissingWasmRefusal,missingWasmDiagnostic} from './llbc_unsigned_outputs.mjs';
test('missing pinned target requires exact normal failure and excludes resource/additional errors',()=>{
 const good={status:1,signal:null,stdout:'',stderr:missingWasmDiagnostic+'\n    at fixture\n'};requireMissingWasmRefusal(good);
 for(const patch of [{status:0},{status:2},{status:124},{status:125},{status:137},{status:null},{signal:'SIGKILL'},{error:new Error('spawn')},{stdout:'out of memory'},{stderr:good.stderr+'out of memory'},{stderr:good.stderr+'\nTypeError: unrelated'},{stderr:'Error: unrelated\n'+missingWasmDiagnostic}])assert.throws(()=>requireMissingWasmRefusal({...good,...patch}));
});
test('attempt directories stay fresh and preserve stale artifacts instead of deleting them',()=>{
 const root=fs.mkdtempSync(path.join(os.tmpdir(),'unsigned-attempts-'));
 try{const prior=path.join(root,'host.mjs');fs.writeFileSync(prior,'previous valid output');const a=freshRunDirectory(root),b=freshRunDirectory(root);assert.notEqual(a,b);assert.deepEqual(fs.readdirSync(a),[]);assert.equal(fs.readFileSync(prior,'utf8'),'previous valid output');requireAbsent([path.join(a,'host.mjs')]);fs.writeFileSync(path.join(a,'host.mjs'),'stale');assert.throws(()=>requireAbsent([path.join(a,'host.mjs')]));assert.equal(fs.readFileSync(path.join(a,'host.mjs'),'utf8'),'stale')}finally{fs.rmSync(root,{recursive:true,force:true})}
});
test('only a complete fresh profile pair can publish and missing files preserve old outputs',()=>{
 const root=fs.mkdtempSync(path.join(os.tmpdir(),'unsigned-publication-'));const run=freshRunDirectory(root);const reports=[{label:'host',profile:64},{label:'wasm32',profile:32}];
 try{fs.writeFileSync(path.join(root,'host.mjs'),'old');for(const label of ['host','wasm32'])for(const ext of ['mjs','d.mts'])fs.writeFileSync(path.join(run,label+'.'+ext),label+' fixture');assert.throws(()=>publishProfiles(root,run,reports.slice(0,1)));fs.rmSync(path.join(run,'wasm32.d.mts'));assert.throws(()=>publishProfiles(root,run,reports));assert.equal(fs.readFileSync(path.join(root,'host.mjs'),'utf8'),'old');fs.writeFileSync(path.join(run,'wasm32.d.mts'),'declarations');const hashes=publishProfiles(root,run,reports);assert.equal(Object.keys(hashes).length,4);assert.equal(fs.readFileSync(path.join(root,'host.mjs'),'utf8'),'host fixture');assert.throws(()=>publishProfiles(root,run,[{label:'host',profile:32},{label:'wasm32',profile:32}]))}finally{fs.rmSync(root,{recursive:true,force:true})}
});
