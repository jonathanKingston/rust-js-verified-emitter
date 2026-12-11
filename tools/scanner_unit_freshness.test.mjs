import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {beginAttempt, bindInputs, hashFile, legacyRuntime, publishScanner, publishedNames} from './scanner_unit_freshness.mjs';
import {checkScannerBoundary} from './scanner_unit_cases.mjs';
function fixture(action) {
 const root=fs.mkdtempSync(path.join(os.tmpdir(),'scanner-freshness-test-'));
 try {
  const output=path.join(root,'output'), input=path.join(root,'source');fs.writeFileSync(input,'source');
  const requestId='a'.repeat(32), attempt=beginAttempt(output,requestId), bindings=bindInputs([input]);
  for(const name of publishedNames)fs.writeFileSync(path.join(attempt,name),'fresh '+name);
  action({output,input,requestId,attempt,bindings});
 } finally {fs.rmSync(root,{recursive:true,force:true});}
}
test('fresh scanner publication binds every output and retains attempt receipt',()=>fixture(f=>{
 const report=publishScanner(f.output,f.attempt,{requestId:f.requestId,bindings:f.bindings});
 assert.equal(report.complete,true);assert.deepEqual(Object.keys(report.publishedFiles),publishedNames);
 assert.equal(fs.readFileSync(path.join(f.output,'report.json'),'utf8'),fs.readFileSync(path.join(f.attempt,'report.json'),'utf8'));
 for(const name of publishedNames)assert.equal(hashFile(path.join(f.output,name)),report.publishedFiles[name]);
}));
test('changed input, absent output and empty output cannot publish acceptance',()=>{
 for(const mode of ['input','missing','empty'])fixture(f=>{
  if(mode==='input')fs.writeFileSync(f.input,'changed');
  if(mode==='missing')fs.unlinkSync(path.join(f.attempt,'expected.json'));
  if(mode==='empty')fs.writeFileSync(path.join(f.attempt,'scanner.d.mts'),'');
  assert.throws(()=>publishScanner(f.output,f.attempt,{requestId:f.requestId,bindings:f.bindings}));
  assert(!fs.existsSync(path.join(f.output,'report.json')));
  assert.equal(JSON.parse(fs.readFileSync(path.join(f.attempt,'report.json'))).complete,false);
 });
});
test('new attempts retain old failure logs and never reuse a directory',()=>fixture(f=>{
 fs.writeFileSync(path.join(f.attempt,'command-0.stderr'),'retained failure');
 const next=beginAttempt(f.output,'b'.repeat(32));assert.notEqual(next,f.attempt);
 assert.equal(fs.readFileSync(path.join(f.attempt,'command-0.stderr'),'utf8'),'retained failure');
 assert(!fs.existsSync(path.join(next,'scanner.mjs')));
 assert.throws(()=>beginAttempt(f.output,''));
}));
test('signed-zero boundary fails even with a JSON-only structured comparator',()=>{
 function portable(value,message){assert(value,message);}
 portable.equal=assert.equal;portable.throws=assert.throws;
 portable.deepEqual=(a,b)=>assert.equal(JSON.stringify(a),JSON.stringify(b));
 // This synthetic proxy changes only successful -0 results to +0; the earlier
 // browser comparator would accept it. Other controls use the real boundary below.
 function scan(bytes,phase,headings){
  if(!(bytes instanceof Uint8Array)||bytes.length>0xffffffff)throw new TypeError('Expected a Rust byte slice');
  for(const n of [phase,headings])if(typeof n!=='number'||!Number.isInteger(n)||n<0||n>0xffffffff)throw new RangeError('Expected a Rust u32');
  const length=bytes.length;
  if(length===0)return {phase:phase===0?0:phase,headings:headings===0?0:headings};
  if(phase===0&&headings===0xffffffff)throw Error('Rust panic');
  return {phase:2,headings:1};
 }
 assert.throws(()=>checkScannerBoundary(scan,portable),/strictly equal|Expected values/);
});

test('runtime bindings follow only the actual known legacy import',()=>fixture(f=>{
 const legacy=path.join(f.output,'legacy.mjs');
 for(const name of ['scalar.mjs','scalar-add.mjs']){
  fs.writeFileSync(legacy,`import * as S from "./${name}";`);
  assert.equal(legacyRuntime(legacy),path.join(f.output,name));
 }
 for(const source of ['', 'import * as S from "./unknown.mjs";', 'import * as S from "./scalar.mjs";import * as T from "./scalar-add.mjs";']){
  fs.writeFileSync(legacy,source);assert.throws(()=>legacyRuntime(legacy));
 }
}));
