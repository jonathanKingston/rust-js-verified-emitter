import {requireClosedCompletion} from './aeneas_completion.mjs';
// Harness-only coherent forgery: byte witnesses must pass independently before
// the unchanged source equality rejects the altered call arguments.
import assert from 'node:assert/strict';
import {readFileSync,writeFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {mutateProgramCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireKernelFalseClaim} from './lean_rejection.mjs';
export function forgeClosedCall(certificate,json) {
 const pattern='[(.param 1),(.param 0)]',replacement='[(.param 0),(.param 1)]';
 const programs=[...certificate.matchAll(/^def program(\d+) : Tree := .*$/gm)].filter(m=>m[0].includes(pattern));
 assert.equal(programs.length,1,'Call argument program missing or ambiguous');
 assert.equal(programs[0][0].split(pattern).length,2,'Call argument term missing or ambiguous');
 const from='["param",1],["param",0]',to='["param",0],["param",1]';
 assert.equal(json.split(from).length,2,'Call argument JSON missing or ambiguous');
 return {certificate:mutateProgramCertificate(certificate,Number(programs[0][1]),pattern,replacement,from,to),json:json.replace(from,to)};
}
export function checkClosedCallCertificate(doc,cert) {
 const originalDoc=readFileSync(doc,'utf8'),originalCert=readFileSync(cert,'utf8');
 const forged=forgeClosedCall(originalCert,originalDoc);
 const args=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true',cert];
 try {
  writeFileSync(doc,forged.json);writeFileSync(cert,withoutSourceProofs(forged.certificate));
  const positive=spawnSync('lean',args,{encoding:'utf8'});
  requireClosedCompletion(positive,withoutSourceProofs(forged.certificate),'Byte-coherent closed-call control',JSON.parse(forged.json).functions.length,'callee-only');
  process.stdout.write(positive.stdout);process.stderr.write(positive.stderr);
  writeFileSync(cert,forged.certificate);
  requireKernelFalseClaim(spawnSync('lean',args,{encoding:'utf8'}),'Coherent closed-call argument-order source forgery');
 } finally {writeFileSync(doc,originalDoc);writeFileSync(cert,originalCert);}
 console.log('Coherent closed-call bytes passed independently; full source equality rejected the forgery.');
}
if(process.argv[1]===fileURLToPath(import.meta.url))checkClosedCallCertificate(...process.argv.slice(2));
