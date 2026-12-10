// Completion-accounting units only. Intentional interruptions are neither
// successful certificates nor semantic false-claim rejection evidence.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {readFileSync,writeFileSync,mkdtempSync,existsSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {requireSingleCompletion} from './aeneas_completion.mjs';
import {requireKernelFalseClaim} from './lean_rejection.mjs';
export function checkSingleCompletionUnits(stage,root){
 const out=mkdtempSync(join(stage,'single-completion-'));
 const flags=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true','--root='+out];
 const report={scope:'Synthetic Lean completion-accounting units; interrupted claims are not accepted proofs or semantic negatives.',flags,rows:[]};
 const hash=file=>createHash('sha256').update(readFileSync(file)).digest('hex');
 const save=()=>writeFileSync(join(out,'report.json'),JSON.stringify(report,null,2)+'\n');
 const header='import Lean\nopen Lean Elab Tactic\nnamespace AeneasScalarArtifact\n';
 const proof=name=>'theorem '+name+' : True := by\n  trivial\n';
 const interrupt='theorem json_matches : True := by\n  run_tac (throw (Exception.internal Lean.interruptExceptionId) : TacticM Unit)\n';
 function invoke(name,source){
  const file=join(out,name+'.lean'),compiled=join(out,name+'.olean');
  assert(!existsSync(file)&&!existsSync(compiled));writeFileSync(file,source);
  const result=spawnSync('lean',[...flags,'-o',compiled,file],{cwd:root,encoding:'utf8',maxBuffer:32*1024*1024});
  writeFileSync(file+'.stdout',result.stdout??'');writeFileSync(file+'.stderr',result.stderr??'');
  report.rows.push({name,sourceHash:hash(file),stdoutHash:hash(file+'.stdout'),stderrHash:hash(file+'.stderr'),status:result.status,signal:result.signal,error:result.error?.message??null,compiled:existsSync(compiled)});save();
  assert.equal(result.error,undefined,name+': process startup failure');assert.equal(result.signal,null,name+': OS signal');
  return {file,compiled,result};
 }
 const sourceLedger="'AeneasScalarArtifact.source_eq' does not depend on any axioms\n";
 try{
  const good=header+proof('source_eq')+'#print axioms source_eq\n'+proof('json_matches')+'#print axioms json_matches\nend AeneasScalarArtifact\n';
  const positive=invoke('Positive',good);requireSingleCompletion(positive.result,good);assert(existsSync(positive.compiled));
  const quietSource=header+proof('source_eq')+interrupt+'end AeneasScalarArtifact\n#print axioms AeneasScalarArtifact.source_eq\n';
  const quiet=invoke('InterruptedLegacy',quietSource);
  assert.equal(quiet.result.status,0);assert.equal(quiet.result.stderr,'');assert.equal(quiet.result.stdout,sourceLedger);assert(existsSync(quiet.compiled));
  assert.throws(()=>requireSingleCompletion(quiet.result,quietSource),/final completion ledger missing/);
  assert.throws(()=>requireKernelFalseClaim(quiet.result,'Quiet interruption is not a semantic negative'));
  const guardedSource=header+proof('source_eq')+'#print axioms source_eq\n'+interrupt+'#print axioms json_matches\nend AeneasScalarArtifact\n';
  const guarded=invoke('InterruptedGuarded',guardedSource);
  assert.equal(guarded.result.status,1);assert.equal(guarded.result.stderr,'');assert(!existsSync(guarded.compiled));
  const lines=guarded.result.stdout.trimEnd().split('\n');
  const printLine=guardedSource.split('\n').indexOf('#print axioms json_matches')+1;
  const printColumn='#print axioms '.length; // Lean diagnostic columns are zero based.
  assert.deepEqual(lines,[sourceLedger.trimEnd(),guarded.file+':'+printLine+':'+printColumn+': error(lean.unknownIdentifier): Unknown constant '+String.fromCharCode(96)+'json_matches'+String.fromCharCode(96)]);
  for(const artifact of [guarded.compiled+'.server',guarded.compiled+'.private'])assert(!existsSync(artifact));
  assert.throws(()=>requireSingleCompletion(guarded.result,guardedSource));
  assert.throws(()=>requireKernelFalseClaim(guarded.result,'Named interruption is not a semantic negative'));
  report.complete=true;save();
 }catch(error){report.complete=false;report.failure=String(error);save();throw error;}
 console.log('Single-root completion units passed: both actual claims, quiet interruption refusal and immediate-print detection.');
 return out;
}
if(process.argv[1]&&resolve(process.argv[1])===fileURLToPath(import.meta.url)){
 const[stage,root,...extra]=process.argv.slice(2);assert(stage&&root&&extra.length===0);
 checkSingleCompletionUnits(resolve(stage),resolve(root));
}
