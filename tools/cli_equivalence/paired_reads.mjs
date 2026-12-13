import assert from 'node:assert/strict';
import {join} from 'node:path';
import {requireKernelFalseClaim} from '../lean_rejection.mjs';
import {read,root,run,save} from '../cli_parity/checks.mjs';
import {verifyReads,flow,receiver,cleanup,call} from './indexed_checks.mjs';

const names=['sum','twice','difference'];
const panic={name:'Error',message:'Rust panic'};

function stable(api,name,rows) {
  let count=0;
  for(const [id,values,result] of rows) {
    if(names[id]!==name) continue;
    const input=[...values];
    if(result===null)assert.throws(()=>api[name](input),panic);
    else assert.equal(api[name](input),result);
    assert.deepEqual(input,values);
    count++;
  }
  assert.equal(count,48);
  for(const x of [undefined,-1,3.5,1n,null,NaN,2**32])
    assert.throws(()=>api[name]([x]),{name:'TypeError',message:'Invalid Rust value'});
  return count;
}

function history(api,name,mode,cut) {
  const [a,b]={sum:['0','1'],twice:['1','1'],difference:['2','0']}[name];
  const trace=[],token={};
  const fail=mode==='overflow';
  const receiver=new Proxy([],{get(_t,key) {
    trace.push(key);
    if(cut===trace.length)throw token;
    // The guard sees an empty vector. Both later observations are live.
    if(key==='length') {
      if(trace.length===1)return 0;
      if(mode==='first' || (trace.length===4 && mode==='second'))return 0;
      return 3;
    }
    if(trace.length===3)return fail?(name==='difference'?0:0xffffffff):7;
    return 3;
  }});
  let result;
  try {result=api[name](receiver);}
  catch(e) {
    if(e===token)result='thrown';
    else {assert.equal(e.name,panic.name);assert.equal(e.message,panic.message);result='panic';}
  }
  const expected=['length','length',...(mode==='first'?[]:[a,'length']),
    ...(['first','second'].includes(mode)?[]:[b])];
  assert.deepEqual(trace,expected.slice(0,cut));
  const success=name==='difference'?4:10;
  assert.equal(result,cut?'thrown':mode==='success'?success:'panic');
  return {trace,result};
}

const mutations=[
  ['sum','mode',flow,(_,s)=>{s[16].Assign[1].BinaryOp[0].Add='Wrapping';}],
  ['difference','source',flow,(_,s)=>{s[16].Assign[1].BinaryOp[1].Copy[0].kind.Local=5;}],
  ['sum','stale',flow,(_,s)=>{s[14].Assign[1].Use[0].Copy[0].kind.Projection[0].kind.Local=3;}],
  ['twice','shared',flow,(_,s)=>{s[12].Assign[1].Ref.kind='Mut';}],
  ['sum','destination',call,(_,s)=>{s[13].Call.dest=s[6].Call.dest;}],
  ['sum','loan',call,(_,s)=>{s[13].Call.call.args[0]=s[6].Call.call.args[0];}],
  ['sum','index',call,(_,s)=>{s[6].Call.call.args[1].Const.Untagged.kind.Integer.Unsigned[1]='00';}],
  ['sum','limit',call,(_,s)=>{s[13].Call.call.args[1].Const.Untagged.kind.Integer.Unsigned[1]='4294967295';}],
  ['difference','temp',cleanup,(_,s)=>{s[6].Call.on_unwind.statements.shift();}],
  ['difference','unwind',cleanup,(_,s)=>{s[13].Call.on_unwind.statements.pop();}],
  ['sum','cast',flow,(_,s)=>{s[17].Assign[1].Use[0].Move.kind.Local=5;}],
  ['sum','release',flow,(_,s)=>{s[18].StorageDead=4;}],
  ['twice','binder',receiver,d=>{d.generics.regions[0].late_bound=false;}],
];
const {report,file,out}=await verifyReads({
  source:'tools/cli_equivalence/paired_reads.rs',names,stable,history,mutations,
  modes:['success','first','second','overflow'],nativeRows:144,
});
const model=read(join(root,'proof/LiveWordVectors.lean'));
const forged=save(file('CachedRead.lean'),model+`
open LiveWordVectors
def liveSize : Step Nat Bool Nat := fun n => (.ok 2,n)
def liveRead (_ : Nat) : Step Nat Bool Nat := fun n => (.ok n,n+1)
def plus (a b : Nat) : Except Bool Nat := .ok (a+b)
theorem cached : pairRead liveSize liveRead true plus 1 1 0 = (.ok 0,1) := by rfl
`);
const log=requireKernelFalseClaim(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,forged]),'reused first read');
save(file('CachedRead.log'),log);
const errors=[...log.matchAll(/CachedRead\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
assert.match(errors[0][2],/Tactic .rfl. failed/);
assert(read(forged).split('\n')[Number(errors[0][1])-1].startsWith('theorem cached'));
assert.equal(Object.keys(report.pairs).length,8);
assert.equal(report.native,576);
assert.equal(report.refused.length,26);
assert.equal(report.histories,48);
assert.equal(report.cuts,192);
save(file('report.json'),report);
console.log('Paired reads',report.native,'native comparisons',report.histories,'histories',report.cuts,'exception cuts',report.refused.length,'refusals');
