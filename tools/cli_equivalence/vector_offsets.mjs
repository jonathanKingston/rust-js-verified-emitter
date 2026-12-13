// Checked index offsets on a shared vector. A live length read can throw.
import assert from 'node:assert/strict';
import {join} from 'node:path';
import {requireKernelFalseClaim} from '../lean_rejection.mjs';
import {read,root,run,save} from '../cli_parity/checks.mjs';
import {verifyReads,flow,receiver,cleanup,call} from './indexed_checks.mjs';

const source='tools/cli_equivalence/vector_offsets.rs';
const names=['after','before','far','flag'];
const panic={name:'Error',message:'Rust panic'};
const invalid={name:'TypeError',message:'Invalid Rust value'};
const range={name:'RangeError',message:'Expected a Rust u32'};
const max=0xffffffff;
function stable(api,name,rows) {
  for(const [v,b,i,...expected] of rows) {
    const f=api[name], got=expected[names.indexOf(name)], values=name==='flag'?b:v;
    if(got===null) assert.throws(()=>f([...values],i),panic);
    else assert.equal(f([...values],i),got);
  }
  if(name==='after') assert(Object.is(api[name]([9,-0],-0),-0));
  for(const bad of [undefined,1n,-1,true,1.5,max+1,{valueOf(){assert.fail('coercion')}}]) {
    assert.throws(()=>api[name]([null],bad),invalid);
    assert.throws(()=>api[name]([],bad),range);
  }
  return rows.length;
}
// The guard finishes before arithmetic. Overflow must preclude the
// second length observation, even if that observation itself would throw.
function history(api,name,mode,cut) {
  const token={},trace=[];
  const bit=name==='flag';
  const receiver=new Proxy(bit?[true]:[8],{get(t,key) {
    trace.push(key);
    if(cut===trace.length) throw token;
    if(trace.length<4) return t[key];
    if(key==='length') return mode==='short'?0:max;
    return bit?false:17;
  }});
  const i=mode==='overflow'?(name==='before'?1:max):(name==='before'?2:0);
  let result;
  try {result=api[name](receiver,i);}
  catch(e) {
    if(e===token) result='thrown';
    else {assert.equal(e.name,panic.name);assert.equal(e.message,panic.message);result='panic';}
  }
  if(cut) assert.equal(result,'thrown');
  else {
    assert.equal(result,mode==='success'?(bit?false:17):'panic');
    const key={before:'0',after:'1',flag:'2',far:String(max-1)}[name];
    assert.deepEqual(trace,['length','0','length',...(mode==='overflow'?[]:['length']),
      ...(mode==='success'?[key]:[])]);
  }
  return {result,trace};
}
function high(api,limit,expected) {
  const trace=[];
  const receiver=new Proxy([],{get(_a,k){
    trace.push(k);
    if(k==='length') return trace.length===1?0:limit;
    assert.equal(k,String(max));
    return 42;
  }});
  if(expected) assert.throws(()=>api.far(receiver,1),expected);
  else assert.equal(api.far(receiver,1),42);
  assert.deepEqual(trace,expected?['length','length']:['length','length',String(max)]);
}
const mutations=[
  ['after','mode',flow,(_,s)=>{s[9].Assign[1].BinaryOp[0].Add='Wrapping';}],
  ['before','op',flow,(_,s)=>{s[9].Assign[1].BinaryOp[0]={Mul:'Panic'};}],
  ['after','source',flow,(_,s)=>{s[8].Assign[1].Use[0].Copy[0].kind.Local=8;}],
  ['after','stale',flow,(_,s)=>{s[9].Assign[1].BinaryOp[1].Copy[0].kind.Local=2;}],
  ['flag','witness',flow,(_,s)=>{s[9].Assign[1].BinaryOp[1].Copy[1]=s[15].Assign[1].Use[0].Copy[1];}],
  ['after','literal',flow,(_,s)=>{s[9].Assign[1].BinaryOp[2].Const.Untagged.kind.Integer.Unsigned[1]='01';}],
  ['far','limit',flow,(_,s)=>{s[9].Assign[1].BinaryOp[2].Const.Untagged.kind.Integer.Unsigned[1]='4294967296';}],
  ['after','skip',flow,(_,s)=>{s[10].Assign[1].Use[0].Move.kind.Local=7;}],
  ['after','cast',flow,(_,s)=>{s[12].Assign[1].UnaryOp[0].Cast.Scalar.Integer.Unsigned='U32';}],
  ['after','widen',flow,(_,s)=>{s[12].Assign[1].UnaryOp[1].Move.kind.Local=8;}],
  ['after','retire',flow,(_,s)=>{s[19].StorageDead=2;}],
  ['after','index',call,(_,s)=>{s[14].Call.call.args[1].Move.kind.Local=6;}],
  ['after','live-temp',cleanup,(_,s)=>{s[14].Call.on_unwind.statements.shift();}],
  ['before','cleanup',cleanup,(_,s)=>{s[14].Call.on_unwind.statements.pop();}],
  ['after','loan',receiver,d=>{d.signature.inputs[0].Untagged.Ref[2]='Mut';}],
];
const {report,file,out}=await verifyReads({
  source,names,stable,history,mutations,modes:['success','short','overflow'],nativeRows:48,
  extra(name,width,before,after) {
    if(name==='far') {
      for(const api of [before,after]) high(api,max,panic);
      high(before,max+1,null);
      high(after,max+1,width==='host'?null:invalid);
    }
  },
});
const model=read(join(root,'proof/LiveWordVectors.lean'));
const forged=save(file('ObserveEarly.lean'),model+`
open LiveWordVectors
def liveSize : Step Nat Bool Nat := fun n => (.ok 7,n+1)
def liveRead (_ : Nat) : Step Nat Bool Nat := fun n => (.ok 3,n+1)
theorem early : offsetRead liveSize liveRead true false true 4294967295 1 false 0 = (.error true,1) := by rfl
`);
const log=requireKernelFalseClaim(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,forged]),'length observed before arithmetic');
save(file('ObserveEarly.log'),log);
const errors=[...log.matchAll(/ObserveEarly\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
assert.match(errors[0][2],/Tactic .rfl. failed/);
assert(read(forged).split('\n')[Number(errors[0][1])-1].startsWith('theorem early'));
assert.equal(Object.keys(report.pairs).length,10);
assert.equal(report.native,768);
assert.equal(report.refused.length,30);
assert.equal(report.histories,48);
assert.equal(report.cuts,192);
save(file('report.json'),report);
console.log('Offset reads',report.native,'native comparisons',report.histories,'histories',report.cuts,'exception cuts',report.refused.length,'refusals');
