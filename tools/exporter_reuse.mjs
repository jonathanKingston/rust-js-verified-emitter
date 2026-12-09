// Real exporter equivalence and batch isolation; every positive certificate is
// still checked in a separate kernel invocation after all output comparisons.
import assert from 'node:assert/strict';
import {execFileSync,spawnSync} from 'node:child_process';
import {mkdirSync,writeFileSync,readFileSync,existsSync,rmSync} from 'node:fs';
import {join} from 'node:path';
const [root,fixture,module,prefix,first,last,...options]=process.argv.slice(2);
const out=join(fixture,'exporter-reuse');rmSync(out,{recursive:true,force:true});mkdirSync(out,{recursive:true});
const driver=join(root,'proof/RunAeneasScalar.lean'),source=join(root,'proof/ExportAeneasScalar.lean');
const manifest=join(out,'requests.json'),report=join(out,'report.json');
const refused=options.find(option=>option.startsWith('--refusal='));
const flags=options.filter(option=>!option.startsWith('--refusal='));
const names=[first,refused?refused.slice('--refusal='.length):'missing_reuse_fixture',last];
const requests=names.map((name,i)=>[module,`${prefix}.${name}`,join(out,`${i}.json`),join(out,`${i}.lean`),`${i}.json`,...flags]);
const run=(entry,args)=>execFileSync('lean',['-DwarningAsError=true','--run',entry,...args],{stdio:'inherit'});
writeFileSync(manifest,JSON.stringify(requests));run(driver,['--batch',module,manifest,report]);
const results=JSON.parse(readFileSync(report,'utf8'));
assert.equal(results.length,3);assert.deepEqual(results.map(r=>r.exit_code),[0,1,0]);
assert.match(results[1].error,/unknown|not found|missing|outside current admission/);
assert(!existsSync(requests[1][2])&&!existsSync(requests[1][3]));
for(const i of [0,2]){
 const doc=readFileSync(requests[i][2],'utf8'),cert=readFileSync(requests[i][3],'utf8');
 for(const entry of [source,driver]){
  run(entry,requests[i]);
  assert.equal(readFileSync(requests[i][2],'utf8'),doc);
  assert.equal(readFileSync(requests[i][3],'utf8'),cert);
 }
 execFileSync('lean',['-j1','-M4096','-DElab.async=false','-DwarningAsError=true',requests[i][3]],{stdio:'inherit'});
}
// Malformed, empty, oversized and cross-module batches fail before any request.
const probe=[...requests[0]];probe[2]=join(out,'must-not-write.json');probe[3]=join(out,'MustNotWrite.lean');
for(const [i,bad] of [null,[],Array(257).fill(probe),[probe,['Other',...requests[2].slice(1)]]].entries()){
 const input=join(out,`bad-${i}.json`),output=join(out,`bad-${i}-report.json`);
 writeFileSync(input,JSON.stringify(bad));
 const result=spawnSync('lean',['-DwarningAsError=true','--run',driver,'--batch',module,input,output],{encoding:'utf8'});
 assert.equal(result.error,undefined);assert.equal(result.signal,null);assert.notEqual(result.status,0);assert(!existsSync(output));
 assert(!existsSync(probe[2])&&!existsSync(probe[3]));
}
console.log('Exporter source, compiled-single and shared-environment batch outputs match exactly; isolated kernel checks, failure recovery and batch admission checks passed.');
