// Exercise proof construction against literal strings, not a native evaluator.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {writeFileSync,mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {requireKernelFalseClaim,requireLeanSuccess} from './lean_rejection.mjs';
const [stage,root]=process.argv.slice(2);
const directory=join(stage,'encoding-tests');mkdirSync(directory,{recursive:true});
const source=join(directory,'Encoding.lean'),bytes=join(directory,'bytes.txt');
const a='a'.repeat(500),b='b'.repeat(500),special='😀λ\u0000\n"\\';
const literal=JSON.stringify;
const header='import AeneasEncoding\nset_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\n';
// The large literal concatenation previously consumed gigabytes during rfl.
const theorem=`theorem exact : (${literal(a)} ++ ${literal(b)}) = include_str "bytes.txt" := by\n  byte_string_finish\n#print axioms exact\n`;
writeFileSync(bytes,a+b);writeFileSync(source,header+theorem);
const args=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true',source];
{const checked=spawnSync('lean',args,{cwd:root,env:process.env,encoding:'utf8'});requireLeanSuccess(checked,'Exact-byte positive',"'exact' depends on axioms:");process.stdout.write(checked.stdout);process.stderr.write(checked.stderr);}
for(const corrupted of [a+b+' ',a+b.slice(0,-1)+'c']){
 writeFileSync(bytes,corrupted);
 requireKernelFalseClaim(spawnSync('lean',args,{cwd:root,env:process.env,encoding:'utf8'}),'Changed exact bytes');
}
writeFileSync(bytes,special);
writeFileSync(source,header+`theorem exact : (${literal(special.slice(0,2))} ++ ${literal(special.slice(2))}) = include_str "bytes.txt" := by\n  byte_string_finish\n#print axioms exact\n`);
{const checked=spawnSync('lean',args,{cwd:root,env:process.env,encoding:'utf8'});requireLeanSuccess(checked,'Exact-byte positive',"'exact' depends on axioms:");process.stdout.write(checked.stdout);process.stderr.write(checked.stderr);}

// The whole-document theorem sees one deeply nested include_str even when
// every program on the left already has a small compositional certificate.
const chunks=Array.from({length:32},(_,i)=>literal([i,'λ😀','word'.repeat(85)])+'\n');
const document=chunks.join('');
assert(Buffer.byteLength(document)>10794);
const largeSource=join(directory,'Document.lean');
writeFileSync(largeSource,header+
  'theorem document_bytes : ('+chunks.map(literal).join(' ++ ')+') = include_str "document.txt" := by\n'+
  '  byte_string_prepare\n  byte_string_finish\n#print axioms document_bytes\n');
function documentProof(contents) {
  writeFileSync(join(directory,'document.txt'),contents);
  return spawnSync('lean',[...args.slice(0,-1),largeSource],
    {cwd:root,env:process.env,encoding:'utf8',timeout:600000,maxBuffer:64*1024*1024});
}
const result=documentProof(document);
if(result.status!==0) process.stderr.write((result.stderr??'')+(result.stdout??'').slice(0,2000));
const ledger=requireLeanSuccess(result,'Large document',"'document_bytes' depends on axioms:");
const match=ledger.match(/^'document_bytes' depends on axioms: \[([^\]]+)\]$/m);
assert(match,ledger);
for(const axiom of match[1].split(/,\s*/)) assert(['propext','Quot.sound','Classical.choice'].includes(axiom),axiom);
process.stdout.write(ledger);
for (const changed of [document+' ',document.replace('word','wOrd')]) {
  const diagnostic=requireKernelFalseClaim(documentProof(changed),'Changed large document');
  const errors=[...diagnostic.matchAll(/Document\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
  assert.equal(errors.length,1);
  assert.match(errors[0][2],/Tactic .rfl. failed/);
}
console.log('Exact-byte checks passed for concatenation, large documents, Unicode, escapes, NUL and changed bytes.');
