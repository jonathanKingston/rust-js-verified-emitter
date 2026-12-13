// Harness completion accounting, not an additional proof or source certificate.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {spawn} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {requireLeanSuccess} from './lean_rejection.mjs';
export function requireClosedCompletion(result,certificate,label,count,mode='whole') {
 const final="'AeneasCallsArtifact.json_matches' depends on axioms:";
 const diagnostic=requireLeanSuccess(result,label,final);
 const names=[...certificate.matchAll(/^theorem ((?:callee_eq|source_eq)\d+)\b/gm)].map(m=>m[1]);
 assert(Number.isSafeInteger(count)&&count>0&&count<=256,label+': explicit function count required');
 let excluded;
 if(typeof mode==='object'&&mode!==null){
  assert.deepEqual(Reflect.ownKeys(mode).sort(),['index','kind'],label+': invalid completion mode keys');
  assert.equal(mode.kind,'source-excluded',label+': unknown completion mode');
  assert(Number.isSafeInteger(mode.index)&&mode.index>=0&&mode.index<count,label+': invalid excluded source index');
  excluded=mode.index;
 }else assert(['whole','callee-only'].includes(mode),label+': unknown completion mode');
 const expected=Array.from({length:count},(_,i)=>mode==='callee-only'||i===excluded?['callee_eq'+i]:['callee_eq'+i,'source_eq'+i]).flat();
 assert.deepEqual([...names].sort(),expected.sort(),label+': incomplete/extra closed source declarations');
 assert.equal(new Set(names).size,names.length,label+': duplicate source claim');
 const actual=[...result.stdout.matchAll(/^'AeneasCallsArtifact\.((?:callee_eq|source_eq)\d+)' (?:depends on axioms:|does not depend on any axioms)/gm)].map(m=>m[1]);
 assert.deepEqual(actual.sort(),expected.sort(),label+': incomplete/extra checked source ledgers');
 assert.equal(result.stdout.split(final).length,2,label+': missing/duplicate final JSON ledger');
 for(const name of names){
  assert.equal(certificate.split('#print axioms '+name+'\n').length,2,label+': missing/duplicate claim print '+name);
  const lines=certificate.split('\n');
  const header=lines.findIndex(line=>new RegExp('^theorem '+name+'\\b').test(line));
  const next=lines.slice(header+1).find(line=>line.length>0&&!/^\s/.test(line));
  assert.equal(next,'#print axioms '+name,label+': claim print must immediately follow proof '+name);
  const qualified='AeneasCallsArtifact.'+name;
  const ledgers=result.stdout.split('\n').filter(line=>line.startsWith("'"+qualified+"' depends on axioms:")||line==="'"+qualified+"' does not depend on any axioms");
  assert.equal(ledgers.length,1,label+': missing/duplicate checked claim '+name);
 }
 return diagnostic;
}

// Single-root output has exactly one source theorem and one byte theorem.
// A later successful command alone cannot certify either earlier claim.
export function requireSingleCompletion(result,certificate,label='Single-root certificate') {
 const final="'AeneasScalarArtifact.json_matches' ";
 const diagnostic=requireLeanSuccess(result,label,final);
 const expected=['source_eq','json_matches'];
 const declarations=[...certificate.matchAll(/^theorem (\w+)\b/gm)].map(m=>m[1]);
 assert.deepEqual(declarations,expected,label+': incomplete/extra single-root declarations');
 const actual=[...result.stdout.matchAll(/^'AeneasScalarArtifact\.([^']+)' (?:depends on axioms: \[[^\n]*\]|does not depend on any axioms)$/gm)].map(m=>m[1]);
 assert.deepEqual(actual,expected,label+': incomplete/extra single-root ledgers');
 for(const name of expected){
  const directive='#print axioms '+name;
  assert.equal(certificate.split(directive+'\n').length,2,label+': missing/duplicate claim print '+name);
  const lines=certificate.split('\n');
  const header=lines.findIndex(line=>new RegExp('^theorem '+name+'\\b').test(line));
  const next=lines.slice(header+1).find(line=>line.length>0&&!/^\s/.test(line));
  assert.equal(next,directive,label+': claim print must immediately follow proof '+name);
 }
 return diagnostic;
}

// Forward each stream as it arrives. A failed positive proof must leave the
// original diagnostic in the verification log, even if it exceeds spawnSync's
// buffer or the completion check itself fails. Keep the streams separate for
// the existing ledger and process checks.
async function checkCertificate(single, json, certificate) {
 const flags=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true',certificate];
 const child=spawn('lean',flags,{stdio:['ignore','pipe','pipe']});
 const result={stdout:'',stderr:''};
 for(const name of ['stdout','stderr']){
  const stream=child[name];
  stream.setEncoding('utf8');
  stream.on('data',text=>{result[name]+=text;process[name].write(text);});
  stream.on('error',error=>{result.error??=error;});
 }
 child.on('error',error=>{result.error??=error;});
 await new Promise(resolve=>child.once('close',(status,signal)=>{
  Object.assign(result,{status,signal});
  resolve();
 }));
 try {
  const source=readFileSync(certificate,'utf8');
  if(single)requireSingleCompletion(result,source);
  else requireClosedCompletion(result,source,'Whole closed compilation unit',JSON.parse(readFileSync(json,'utf8')).functions.length);
 } catch(error) {
  const {status,signal}=result;
  console.error('Lean positive check failed',JSON.stringify({certificate,status,signal,error:result.error?.message??null}));
  throw error;
 }
}

if(process.argv[1]===fileURLToPath(import.meta.url)){
 const args=process.argv.slice(2);
 const single=args[0]==='--single';
 if(single)assert.equal(args.length,2,'usage: aeneas_completion.mjs --single CERTIFICATE');
 const [json,certificate]=single?[undefined,args[1]]:args;
 try {await checkCertificate(single,json,certificate);}
 catch(error){console.error(error);process.exitCode=1;}
}
