// Retain the original changed-byte/tree mutations and additionally ensure that
// coherent argument-order forgeries fail source equality, not incidental bytes.
import {readFileSync,writeFileSync} from 'node:fs';
import {execFileSync,spawnSync} from 'node:child_process';
import {mutateCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireLeanRejection} from './lean_rejection.mjs';
const [doc,cert]=process.argv.slice(2);
const originalDoc=readFileSync(doc,'utf8'),originalCert=readFileSync(cert,'utf8');
const from='["param",1],["param",0]',to='["param",0],["param",1]';
const forged=mutateCertificate(originalCert,'[(.param 1),(.param 0)]','[(.param 0),(.param 1)]',from,to);
const args=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true',cert];
try {
  writeFileSync(doc,originalDoc.replaceAll(from,to));
  writeFileSync(cert,withoutSourceProofs(forged));
  execFileSync('lean',args,{stdio:'inherit'});
  writeFileSync(cert,forged);
  requireLeanRejection(spawnSync('lean',args,{encoding:'utf8'}),'Coherent closed-call argument-order forgery');
} finally {
  writeFileSync(doc,originalDoc);writeFileSync(cert,originalCert);
}
console.log('Closed-call coherent byte-only control passed; source proof rejected the argument-order forgery.');
