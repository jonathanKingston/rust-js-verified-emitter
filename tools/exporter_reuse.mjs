// Real exporter equivalence and batch isolation. Every positive certificate
// keeps its separate kernel check; no proof result is cached or substituted.
import assert from 'node:assert/strict';
import {execFileSync,spawnSync} from 'node:child_process';
import {mkdirSync,writeFileSync,readFileSync,existsSync,rmSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {requireLeanSuccess} from './lean_rejection.mjs';

// Exact complete-stream equality excludes appended resource/infrastructure
// failures without copying a second fatal-pattern registry. These diagnostics
// are pinned in the accompanying actual/historical source-bound receipts.
const badBatchMessages={
 'json-array':"expected JSON array, got 'null'",
 'shape-or-module':'batch requires 1..256 requests for one source module',
};
function processShape(result,status,label) {
 assert(result&&typeof result==='object',label+': missing process result');
 assert.equal(result.error,undefined,label+': process failed to start');
 assert.equal(result.signal,null,label+': process terminated by signal');
 assert.equal(result.status,status,label+': wrong normal process exit');
 assert.equal(typeof result.stdout,'string',label+': stdout not captured');
 assert.equal(typeof result.stderr,'string',label+': stderr not captured');
}
export function requireAbsent(paths,label) {
 for(const path of paths)assert.equal(existsSync(path),false,label+': unexpected artifact '+path);
}
export function requireBatchSuccess(result) {
 processShape(result,0,'batch process');
 assert.equal(result.stdout,'','batch process: unexpected stdout');
 assert.equal(result.stderr,'','batch process: unexpected stderr');
}
export function requireBadBatch(result,reason) {
 assert(Object.hasOwn(badBatchMessages,reason),'unknown bad-batch reason');
 processShape(result,1,'bad batch process');
 assert.equal(result.stdout,'','bad batch process: unexpected stdout');
 assert.equal(result.stderr,'uncaught exception: '+badBatchMessages[reason]+'\n','bad batch process: wrong exact admission reason');
}
function entryShape(entry,label) {
 assert(entry&&typeof entry==='object'&&!Array.isArray(entry),label+': missing report entry');
 assert.deepEqual(Object.keys(entry).sort(),['error','exit_code'],label+': unexpected report fields');
 assert.equal(typeof entry.error,'string',label+': missing report error text');
}
export function requirePositiveRequest(entry,label) {
 entryShape(entry,label);assert.equal(entry.exit_code,0,label+': request failed');assert.equal(entry.error,'',label+': unexpected request error');
}
export function requireFailedRequest(entry,request,reason) {
 // A request result is NOT a process result. Do not fake a normal exit1 wrapper.
 entryShape(entry,'refused request');assert.equal(entry.exit_code,1,'refused request: wrong request code');
 assert(Array.isArray(request)&&request.length>=5,'refused request: malformed request');
 const declaration=request[1];
 assert(typeof declaration==='string'&&/^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*$/.test(declaration),'refused request: invalid declaration identity');
 let expected;
 if(reason==='public-product') {
  assert(declaration.endsWith('.record_loop')&&request[5]==='--closed-calls','wrong public-product refusal request');
  expected='public product signatures are outside current admission';
 } else {
  assert.equal(reason,'missing-constant','unknown request-refusal reason');
  assert(declaration.endsWith('.missing_reuse_fixture')&&request.length===5,'wrong missing-constant refusal request');
  expected='Unknown constant '+String.fromCharCode(96)+declaration+String.fromCharCode(96);
 }
 assert.equal(entry.error,expected,'refused request: wrong exact admission reason');
}
export function requireThreeRequestReport(results,requests,reason) {
 assert(Array.isArray(results)&&Array.isArray(requests),'batch report/request arrays required');
 assert.equal(requests.length,3,'reuse control requires three requests');
 assert.equal(results.length,3,'batch report must contain all three entries');
 requirePositiveRequest(results[0],'first request');
 requireFailedRequest(results[1],requests[1],reason);
 requirePositiveRequest(results[2],'last request');
}
export function runExporterReuse(argv) {
const [root,fixture,module,prefix,first,last,...options]=argv;
const out=join(fixture,'exporter-reuse');rmSync(out,{recursive:true,force:true});mkdirSync(out,{recursive:true});
const driver=join(root,'proof/RunAeneasScalar.lean'),source=join(root,'proof/ExportAeneasScalar.lean');
const manifest=join(out,'requests.json'),report=join(out,'report.json');
const refused=options.find(option=>option.startsWith('--refusal='));
const flags=options.filter(option=>!option.startsWith('--refusal='));
const names=[first,refused?refused.slice('--refusal='.length):'missing_reuse_fixture',last];
const requests=names.map((name,i)=>[module,`${prefix}.${name}`,join(out,`${i}.json`),join(out,`${i}.lean`),`${i}.json`,...flags]);
const run=(entry,args)=>execFileSync('lean',['-DwarningAsError=true','--run',entry,...args],{stdio:'inherit'});
requireAbsent([report,...requests.flatMap(r=>[r[2],r[3]])],'batch before');
writeFileSync(manifest,JSON.stringify(requests));
const batch=spawnSync('lean',['-DwarningAsError=true','--run',driver,'--batch',module,manifest,report],{encoding:'utf8'});
requireBatchSuccess(batch);
const results=JSON.parse(readFileSync(report,'utf8'));
requireThreeRequestReport(results,requests,refused?'public-product':'missing-constant');
requireAbsent([requests[1][2],requests[1][3]],'refused middle request');
for(const i of [0,2]){
 const doc=readFileSync(requests[i][2],'utf8'),cert=readFileSync(requests[i][3],'utf8');
 for(const entry of [source,driver]){
  run(entry,requests[i]);
  assert.equal(readFileSync(requests[i][2],'utf8'),doc);
  assert.equal(readFileSync(requests[i][3],'utf8'),cert);
 }
 const checked=spawnSync('lean',['-j1','-M4096','-DElab.async=false','-DwarningAsError=true',requests[i][3]],{encoding:'utf8'});
 // Use the existing central guard and currently emitted final marker. The
 // separate completion-hardening work owns any stronger common claim API.
 const completion=flags.includes('--closed-calls')?"'AeneasCallsArtifact.json_matches' depends on axioms:":"'AeneasScalarArtifact.source_eq' depends on axioms:";
 process.stdout.write(requireLeanSuccess(checked,'Exporter reuse independent positive certificate',completion));
}
// These four malformed manifest controls fail before request processing.
// Individual bad argument forms are reported per request; I/O failures are not
// transactional. Failed entries are never consumed as successful outputs.
const probe=[...requests[0]];probe[2]=join(out,'must-not-write.json');probe[3]=join(out,'MustNotWrite.lean');
const other=[...requests[2]];other[0]='Other';other[2]=join(out,'must-not-write-other.json');other[3]=join(out,'MustNotWriteOther.lean');
const sentinels=[probe[2],probe[3],other[2],other[3]];
for(const [i,bad] of [null,[],Array(257).fill(probe),[probe,other]].entries()){
 const input=join(out,`bad-${i}.json`),output=join(out,`bad-${i}-report.json`);
 requireAbsent([output,...sentinels],'bad batch before');
 writeFileSync(input,JSON.stringify(bad));
 const result=spawnSync('lean',['-DwarningAsError=true','--run',driver,'--batch',module,input,output],{encoding:'utf8'});
 requireBadBatch(result,bad===null?'json-array':'shape-or-module');
 requireAbsent([output,...sentinels],'bad batch after');
}
console.log('Exporter source, compiled-single and shared-environment batch outputs match exactly; isolated kernel checks, failure recovery and batch admission checks passed.');

}
if(process.argv[1]&&resolve(process.argv[1])===fileURLToPath(import.meta.url))runExporterReuse(process.argv.slice(2));
