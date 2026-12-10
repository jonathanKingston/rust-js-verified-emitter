// Proof-construction unit checks, not Rust extraction or compiler preservation.
// Intentionally failed resource probes are never semantic false-claim evidence.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {readFileSync,writeFileSync,mkdtempSync,existsSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {requireLeanSuccess,requireKernelFalseClaim} from './lean_rejection.mjs';
const escape=text=>text.replace(/[.*+?^${}()|[\]\\]/g,'\\$&');
const reasons={heartbeat:'maximum number of heartbeats (synthetic injection)',recursion:'maximum recursion depth (synthetic injection)',internal:'internal exception: isDefEqStuck'};
export function requirePropagation(result,{kind,file,target,compiled,hasFile=existsSync}) {
 assert.equal(result.error,undefined,'resource unit process could not start');
 assert.equal(result.signal,null,'resource unit process received an OS signal');
 assert.equal(result.status,1,'named resource/interruption unit must fail checking');
 assert.equal(typeof result.stdout,'string');assert.equal(result.stderr,'','unexpected resource unit stderr');
 assert.equal(hasFile(compiled),false,'failed resource unit left a compiled artifact');
 const lines=result.stdout.trimEnd().split('\n');
 assert.equal(lines[0],'Lean.Meta.isDefEqStuckExceptionId : InternalExceptionId');
 if(kind==='interrupt') {
  assert.equal(lines.length,3);
  assert.match(lines[1],new RegExp('^'+escape(file)+':\\d+:\\d+: error\\(lean\\.unknownIdentifier\\): Unknown constant '+String.fromCharCode(96)+escape(target)+String.fromCharCode(96)+'$'));
  assert.equal(lines[2],'INJECTION_AFTER_COMMAND');
 } else {
  assert(Object.hasOwn(reasons,kind),'unknown resource unit kind');assert.equal(lines.length,4);
  assert.match(lines[1],new RegExp('^'+escape(file)+':\\d+:\\d+: error: '+escape(reasons[kind])+'$'));
  assert.equal(lines[2],"'"+target+"' depends on axioms: [sorryAx]");
  assert.equal(lines[3],'INJECTION_AFTER_COMMAND');
 }
 // sorryAx above is only the failed-elaboration placeholder after an intentional
 // resource/internal error. No positive proof or semantic rejection is accepted.
}
export function requireReflDepth(result,{file,compiled,hasFile=existsSync}) {
 assert.equal(result.error,undefined);assert.equal(result.signal,null);assert.equal(result.status,1);
 assert.equal(result.stderr,'');assert.equal(hasFile(compiled),false);
 let lines=result.stdout.trimEnd().split('\n');
 // Current predicate simplification reports three pinned internal-syntax errors
 // before propagating the deliberately injected depth failure. Historical scalar
 // proofs reported none. Neither stream is accepted proof/rejection evidence.
 if(lines.length===9){
  const location=new RegExp('^'+escape(file)+':(\\d+):(\\d+): error: internal exception: unsupportedSyntax$');
  const first=lines[2].match(location);assert(first,'unexpected depth preamble');
  for(const line of lines.slice(2,5))assert.equal(line,lines[2],'nonidentical depth preamble');
  assert.equal(lines[5],file+':'+first[1]+':'+first[2]+': error: maximum recursion depth has been reached');
  lines=[...lines.slice(0,2),...lines.slice(5)];
 }
 assert.equal(lines.length,6);
 assert.equal(lines[0],"'nonSimpCopy_eq' depends on axioms: [propext]");
 assert.equal(lines[1],"'known_true_resource_goal' depends on axioms: [propext]");
 assert.match(lines[2],new RegExp('^'+escape(file)+':\\d+:\\d+: error: maximum recursion depth has been reached$'));
 assert.equal(lines[3],'use '+String.fromCharCode(96)+'set_option maxRecDepth <num>'+String.fromCharCode(96)+' to increase limit');
 assert.equal(lines[4],'use '+String.fromCharCode(96)+'set_option diagnostics true'+String.fromCharCode(96)+' to get diagnostic information');
 assert.equal(lines[5],"'scalar_finish_resource_attempt' depends on axioms: [propext, sorryAx]");
 // This true claim exhausted the intentionally lowered recursion limit. The
 // generic false-claim guard must refuse to treat that as checking evidence.
 assert.throws(()=>requireKernelFalseClaim(result,'True depth-resource unit'));
}
const header='import AeneasScalarTactics\nimport AeneasCalls\nset_option Aeneas.customDoElab false\nopen Lean Elab Tactic Meta Aeneas Aeneas.Std AeneasScalar\n';
export function checkReturnProofs(stage,root) {
 const out=mkdtempSync(join(stage,'return-proof-checks-'));
 const flags=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true','--root='+out];
 const report={scope:'Proof-construction unit checks only; failed resource probes are not false-proof rejection evidence.',kernelFlags:flags,results:[]};
 const hash=file=>createHash('sha256').update(readFileSync(file)).digest('hex');
 const save=()=>writeFileSync(join(out,'report.json'),JSON.stringify(report,null,2)+'\n');
 function invoke(name,source) {
  const file=join(out,name+'.lean'),compiled=join(out,name+'.olean');
  assert(!existsSync(file)&&!existsSync(compiled));writeFileSync(file,source);
  const args=[...flags,'-o',compiled,file],r=spawnSync('lean',args,{cwd:root,env:process.env,encoding:'utf8',maxBuffer:32*1024*1024});
  report.results.push({name,args,sourceHash:hash(file),status:r.status,signal:r.signal,error:r.error?String(r.error):null,stdout:r.stdout,stderr:r.stderr,compiled:existsSync(compiled)});save();
  return {file,compiled,result:r};
 }
 function positive(name,source,claims,completion) {
  const {compiled,result}=invoke(name,source);requireLeanSuccess(result,name,completion);
  assert(existsSync(compiled),'completed proof unit artifact missing');
  for(const claim of claims) {
   const prefix="'"+claim+"' ",lines=result.stdout.split('\n').filter(line=>line.startsWith(prefix));
   assert.equal(lines.length,1,'missing/duplicate proof unit ledger '+claim);
   assert(/^(depends on axioms: \[.*\]|does not depend on any axioms)$/.test(lines[0].slice(prefix.length)),'unrecognized proof unit ledger '+claim);
  }
 }
 try {
  positive('Focused',header+'def returnProgram : Tree := .ret (.param 1)\ntheorem focused_return (calls : CallResolver) (u : Unit) (n : U32) :\n  evalCalls calls [Value.unit u,Value.uint n] [] returnProgram =\n  (do return Value.uint (← (Result.ok n))) := by\n  scalar_return_finish [returnProgram] [AeneasScalar.evalCalls,AeneasScalar.evalExpr,Aeneas.Std.pure_tc_eq,Aeneas.Std.bind_tc_eq]\n#print axioms focused_return\n#eval IO.println "RETURN_FOCUSED_COMPLETE"\n',['focused_return'],'RETURN_FOCUSED_COMPLETE');
  positive('Fallback',header+'def returnProgram : Tree := .ret .unit\ntheorem ordinary_fallback (p : Prop) : (p ∧ True) ↔ p := by\n  scalar_return_finish [returnProgram] [and_true]\n#print axioms ordinary_fallback\ntheorem unclosed_state_restores : True ∧ True := by\n  run_tac do\n    let before ← getGoals\n    let saved ← Tactic.saveState\n    let closed ← AeneasScalarProof.tryFocused do\n      evalTactic (← `(tactic| constructor))\n    if closed || (← getGoals).length != 2 then throwError "unclosed attempt incorrectly accepted"\n    saved.restore (restoreInfo := true)\n    if (← getGoals) != before then throwError "original goals were not restored"\n    evalTactic (← `(tactic| exact And.intro True.intro True.intro))\n#print axioms unclosed_state_restores\ntheorem ordinary_error_falls_back : True := by\n  run_tac do\n    let closed ← AeneasScalarProof.tryFocused (throwError "ordinary proof failure")\n    if closed then throwError "ordinary proof failure incorrectly accepted"\n    evalTactic (← `(tactic| exact True.intro))\n#print axioms ordinary_error_falls_back\n#eval IO.println "RETURN_FALLBACK_COMPLETE"\n',['ordinary_fallback','unclosed_state_restores','ordinary_error_falls_back'],'RETURN_FALLBACK_COMPLETE');
  for(const [kind,exception] of [
   ['heartbeat','Exception.error Syntax.missing (.tagged '+String.fromCharCode(96)+'runtime.maxHeartbeats m!"maximum number of heartbeats (synthetic injection)")'],
   ['recursion','Exception.error Syntax.missing (.tagged '+String.fromCharCode(96)+'runtime.maxRecDepth m!"maximum recursion depth (synthetic injection)")'],
   ['interrupt','Exception.internal Lean.interruptExceptionId'],
   ['internal','Exception.internal Lean.Meta.isDefEqStuckExceptionId'],
  ]) {
   const target='injected_'+kind+'_target';
   const {file,compiled,result}=invoke('Resource-'+kind,header+'#check Lean.Meta.isDefEqStuckExceptionId\ntheorem '+target+' : True := by\n  run_tac do\n    let _ ← AeneasScalarProof.tryFocused (throw ('+exception+'))\n    (throwError "INJECTION_FELL_THROUGH" : TacticM Unit)\n#print axioms '+target+'\n#eval IO.println "INJECTION_AFTER_COMMAND"\n');
   requirePropagation(result,{kind,file,target,compiled});
  }
  const depth=invoke('ReflDepth',header+'def nonSimpCopy : Nat → Nat\n  | 0 => 0\n  | n+1 => nonSimpCopy n + 1\ntheorem nonSimpCopy_eq (n : Nat) : nonSimpCopy n = n := by\n  induction n with\n  | zero => rfl\n  | succ n ih => simp only [nonSimpCopy, ih]\n#print axioms nonSimpCopy_eq\nset_option maxRecDepth 128 in\ntheorem known_true_resource_goal : nonSimpCopy 4096 = 4096 ∧ True := by\n  exact And.intro (nonSimpCopy_eq 4096) True.intro\n#print axioms known_true_resource_goal\nset_option maxRecDepth 128 in\ntheorem scalar_finish_resource_attempt : nonSimpCopy 4096 = 4096 ∧ True := by\n  scalar_finish []\n#print axioms scalar_finish_resource_attempt\n');
  requireReflDepth(depth.result,depth);
  report.complete=true;save();
 } catch(error) {report.complete=false;report.failure=String(error);save();throw error;}
 console.log('Aeneas return-proof construction units passed: focused, fallback, state restoration and five resource/interruption controls.');
 return out;
}
if(process.argv[1]&&resolve(process.argv[1])===fileURLToPath(import.meta.url)) {
 const [stage,root,...extra]=process.argv.slice(2);assert(stage&&root&&extra.length===0,'usage: aeneas_return_checks.mjs STAGE ROOT');
 checkReturnProofs(resolve(stage),resolve(root));
}
