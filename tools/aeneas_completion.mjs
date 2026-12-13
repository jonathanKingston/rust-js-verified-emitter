// Harness completion accounting, not an additional proof or source certificate.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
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

if(process.argv[1]===fileURLToPath(import.meta.url)){
 const args=process.argv.slice(2);
 const single=args[0]==='--single';
 if(single)assert.equal(args.length,2,'usage: aeneas_completion.mjs --single CERTIFICATE');
 const [json,certificate]=single?[undefined,args[1]]:args;
 // 8 GiB matches the whole-document and shared-LLBC budgets. The -M limit
 // depends on the runner (it appears to count mapped imported .olean pages):
 // the exact-bytes rfl for nested_matches crossed 4 GiB on the larger
 // public runners while passing on the old ones.
 const result=spawnSync('lean',['-j1','-M8192','-DElab.async=false','-DwarningAsError=true',certificate],{encoding:'utf8'});
 // Surface Lean's own diagnostic before the completion assertions run, so a
 // failed check never reports only "expected normal successful exit0".
 if(result.status!==0||result.signal!==null){
  process.stderr.write(`lean exited status=${result.status} signal=${result.signal} error=${result.error?.message??''}\n`);
  process.stdout.write(result.stdout??'');process.stderr.write(result.stderr??'');
 }
 if(single)requireSingleCompletion(result,readFileSync(certificate,'utf8'));
 else requireClosedCompletion(result,readFileSync(certificate,'utf8'),'Whole closed compilation unit',JSON.parse(readFileSync(json,'utf8')).functions.length);
 process.stdout.write(result.stdout);process.stderr.write(result.stderr);
}
