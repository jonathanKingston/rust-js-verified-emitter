// Owned fresh-run evidence and publication for the source test harness only.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {requireLeanRejection} from './lean_rejection.mjs';
export const missingWasmDiagnostic='Error: complete LLBC unsigned verification requires installed pinned wasm32-unknown-unknown; no synthetic/native32 substitution';
export function requireMissingWasmRefusal(result) {
 requireLeanRejection(result,'missing pinned wasm32 source target',missingWasmDiagnostic);
 assert.equal(result.stdout,'','unexpected missing-target stdout');
 const errors=result.stderr.split('\n').filter(line=>/^(?:\w*Error|uncaught exception):/.test(line));
 assert.deepEqual(errors,[missingWasmDiagnostic],'unexpected additional target-refusal exception');
}
export function requireAbsent(paths) {
 for(const file of paths)assert(!fs.existsSync(file),'stale source artifact: '+file);
}
export function freshRunDirectory(outputRoot) {
 fs.mkdirSync(outputRoot,{recursive:true});return fs.mkdtempSync(path.join(outputRoot,'run-'));
}
export function publishProfiles(outputRoot,runDirectory,reports) {
 assert.deepEqual(reports.map(r=>r.label),['host','wasm32'],'only a complete profile pair publishes');
 assert.deepEqual(reports.map(r=>r.profile),[64,32],'published source profiles must be actual host64/wasm32');
 const files={};const bytes={};
 for(const label of ['host','wasm32'])for(const extension of ['mjs','d.mts']){
  const name=label+'.'+extension,source=path.join(runDirectory,name);
  assert(fs.lstatSync(source).isFile(),'source output must be a regular fresh file');
  bytes[name]=fs.readFileSync(source);assert(bytes[name].length>0,'empty source output');
  files[name]=createHash('sha256').update(bytes[name]).digest('hex');
 }
 // All profiles and files are validated before any canonical fixture is written.
 // I/O failures are not transactional; the completed report is written afterward.
 for(const [name,data] of Object.entries(bytes))fs.writeFileSync(path.join(outputRoot,name),data);
 return files;
}
