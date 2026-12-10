// Causal test-only changes to the actual generated scanner certificate.
import assert from 'node:assert/strict';
import path from 'node:path';
import {requireLeanRejection} from './lean_rejection.mjs';
import {mutateCertificate} from './aeneas_certificate.mjs';
export function wrongScannerDecoder(certificate,namespace) {
 assert(/^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$/.test(namespace));
 const from=`do return encodeRecord0 (← _root_.${namespace}.scan p0 p1 p2)`;
 const to=`do return encodeRecord0 (← _root_.${namespace}.scan p0 (⟨0, by decide⟩ : U32) p2)`;
 const rows=certificate.split('\n').filter(line=>line.startsWith('  | \"'+namespace+'.scan\", '));
 assert.equal(rows.length,1,'selected typed scanner resolver row missing or ambiguous');
 assert.equal(rows[0].split(from).length,2,'selected typed scanner resolver body missing or ambiguous');
 const result=certificate.replace(rows[0],rows[0].replace(from,to));assert.notEqual(result,certificate);
 const marker='theorem callee_eq0';assert.equal(result.split(marker).length,2,'first scanner callee claim missing or ambiguous');
 const prefix=result.slice(0,result.indexOf(marker));
 return {certificate:result,prefix:prefix+'end AeneasCallsArtifact\nrun_meta Lean.logInfo "AENEAS SCANNER TYPED DECODER PREFIX COMPLETE"\n'};
}
export function wrongScannerHeader(certificate,json) {
 const document=JSON.parse(json),header=document.source_target;
 assert.equal(header.pointer_bytes,8);assert.equal(header.lean_pointer_bits,64);
 const term=`(⟨1,"Scanner","${header.target_key}",8,64,`;
 const changed=`(⟨1,"Scanner","${header.target_key}",4,64,`;
 assert.equal(certificate.split(term).length,3,'source header constructors missing or ambiguous');
 const from='"pointer_bytes":8,"lean_pointer_bits":64',to='"pointer_bytes":4,"lean_pointer_bits":64';
 assert.equal(json.split(from).length,2,'source header JSON missing or ambiguous');
 return {certificate:mutateCertificate(certificate,term,changed,from,to),json:json.replace(from,to)};
}

// This one pinned scanner forgery reaches its original source theorem's change
// step. It is not a generic allowance for change, syntax or elaboration errors.
export function requireScannerSourceForgery(result,certificate,filename) {
 const diagnostic=requireLeanRejection(result,'Scanner changed newline source semantics');
 assert(path.isAbsolute(filename),'absolute scanner certificate path required');
 const lines=certificate.split('\n');
 const headers=lines.map((line,index)=>({line,index})).filter(({line})=>/^theorem source_eq1\b/.test(line));
 const prints=lines.map((line,index)=>({line,index})).filter(({line})=>line==='#print axioms source_eq1');
 assert.equal(headers.length,1,'selected scanner source theorem missing or ambiguous');
 assert.equal(prints.length,1,'selected scanner source print missing or ambiguous');
 assert(headers[0].index<prints[0].index,'invalid scanner source proof region');
 const errors=[...result.stdout.matchAll(/^(.+):(\d+):(\d+): error(?:\([^\n]*?\))?: (.*)$/gm)];
 assert.equal(errors.length,1,'scanner forgery requires exactly one checking error');
 const [,file,line,,message]=errors[0];
 assert.equal(file,filename,'scanner failure came from another source');
 assert(Number(line)>headers[0].index+1&&Number(line)<prints[0].index+1,'scanner failure is outside selected proof');
 assert.equal(message,"'change' tactic failed, pattern",'unexpected scanner checking error');
 assert(result.stdout.slice(errors[0].index).includes('\nis not definitionally equal to target\n'),'scanner failure lacks exact definitional inequality');
 assert.equal(result.stderr,'','scanner false claim has unexpected stderr');
 return diagnostic;
}
