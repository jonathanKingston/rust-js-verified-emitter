import assert from 'node:assert/strict';
import {join} from 'node:path';
import {requireKernelFalseClaim} from '../lean_rejection.mjs';
import {read,root,run,save} from '../cli_parity/checks.mjs';
import {verifyReads,flow,cleanup,call} from './indexed_checks.mjs';

const names=['isum','idiff','iprod','fsum','fdiff','fprod'];
const panic={name:'Error',message:'Rust panic'};
const bad={name:'TypeError',message:'Invalid Rust value'};
const args=n=>[[],[0,1],[1]][names.indexOf(n)%3];
const decode=x=>typeof x==='string'?Buffer.from(x,'hex').readDoubleBE(0):x;
function stable(api,name,rows){
  const fn=api[name],params=args(name);
  let count=0;
  for(const [i,a,b,result] of rows){
    if(names[i]!==name)continue;
    const v=Object.freeze([decode(a),decode(b)]);
    if(result===null)assert.throws(()=>fn(v,...params),panic);
    else assert.equal(fn(v,...params),decode(result));
    count++;
  }
  assert.equal(count,name.startsWith('i')?36:64);
  for(const x of [[],[7]])assert.throws(()=>fn(x,...params),panic);
  for(const x of [null,1n,'1',false,...(name.startsWith('i')?[-0,Infinity,2147483648]:[])])
    assert.throws(()=>fn([x,0],...params),bad);
  if(params.length){
    assert.throws(()=>fn([1,2],-1,1),{name:'RangeError',message:'Expected a Rust u32'});
    assert.throws(()=>fn([1,2],0xffffffff,1),panic);
  }
  return count;
}

function history(api,name,mode,cut){
  const fn=api[name],params=args(name),id=names.indexOf(name)%3;
  const [a,b]=[['0','1'],['1','0'],['1','1']][id];
  const trace=[],token={};
  const edge=mode==='edge',integer=name.startsWith('i');
  const [x,y]=!edge?[-7,3]:integer?[[2147483647,1],[-2147483648,1],[-2147483648,-1]][id]:
    [[-0,-0],[-0,0],[-0,1]][id];
  const v=new Proxy([],{get(_,key){
    trace.push(key);
    if(trace.length===cut)throw token;
    if(key==='length'){
      if(trace.length===1||mode==='first'||(mode==='second'&&trace.length===4))return 0;
      return 2;
    }
    if(trace.length===3){
      assert.equal(fn([2,3],...params),[5,1,9][id]);
      return x;
    }
    return y;
  }});
  let result;
  try{result=fn(v,...params);}
  catch(e){
    if(e===token)result='thrown';
    else{assert.equal(e.name,panic.name);assert.equal(e.message,panic.message);result='panic';}
  }
  const expected=['length','length',...(mode==='first'?[]:[a,'length']),
    ...(['first','second'].includes(mode)?[]:[b])];
  assert.deepEqual(trace,expected.slice(0,cut));
  assert.equal(result,cut?'thrown':mode==='ok'?[-4,-10,-21][id]:edge&&!integer?-0:'panic');
  return {trace,result};
}

const mutations=[
  ['isum','wrap',flow,(_,s)=>{s[16].Assign[1].BinaryOp[0].Add='Wrap';}],
  ['isum','witness',flow,(_,s)=>{s[7].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=999;}],
  ['idiff','reused',flow,(_,s)=>{s[28].Assign[1].BinaryOp[2].Copy[0].kind.Local=4;}],
  ['iprod','exit',cleanup,(_,s)=>{s[24].Call.on_unwind.statements.shift();}],
  ['fsum','mode',flow,(_,s)=>{s[15].Assign[1].BinaryOp[0].Add='Panic';}],
  ['fsum','right',flow,(_,s)=>{s[15].Assign[1].BinaryOp[2].Move.kind.Local=2;}],
  ['fsum','loan',call,(_,s)=>{s[12].Call.call.args[0]=s[5].Call.call.args[0];}],
  ['fsum','exit',cleanup,(_,s)=>{s[12].Call.on_unwind.statements.shift();}],
  ['fdiff','index',flow,(_,s)=>{s[7].Assign[1].Use[0].Copy[0].kind.Local=1;}],
  ['fprod','capture',flow,(_,s)=>{s[24].Assign[1].Use[0].Copy[0].kind.Projection[0].kind.Local=4;}],
];
let strict=0;
const {report,file,out}=await verifyReads({
  source:'tools/cli_equivalence/numeric_pairs.rs',names,stable,history,mutations,
  modes:['ok','first','second','edge'],nativeRows:300,
  extra(name,_width,before,after){
    const v=()=>{let seen=0;return new Proxy([],{get(_,k){
      if(k==='length')return ++seen===1?0:2;
      return null;
    }});};
    assert.equal(before[name](v(),...args(name)),0);
    assert.throws(()=>after[name](v(),...args(name)),bad);
    strict++;
  },
});
assert.equal(report.native,1200);
assert.equal(report.histories,96);
assert.equal(report.cuts,384);
assert.equal(report.refused.length,20);
assert.equal(Object.keys(report.pairs).length,14);
assert.equal(strict,24);
const model=read(join(root,'proof/LiveWordVectors.lean'));
const claim='theorem signed_upper : narrowSigned true 2147483648 = .error true := by rfl';
assert.equal(model.split(claim).length,2);
const src=save(file('Upper.lean'),model.replace(claim,claim.replace('.error true','.ok 2147483648')));
const result=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,src]);
const log=requireKernelFalseClaim(result,'inclusive signed upper bound');
save(file('Upper.log'),log);
const errors=[...log.matchAll(/Upper\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
assert.match(errors[0][2],/Tactic .rfl. failed/);
assert(read(src).split('\n')[Number(errors[0][1])-1].startsWith('theorem signed_upper'));
save(file('report.json'),{...report,strict});
console.log('Paired numbers',report.native,'native comparisons',report.histories,'histories',
  report.cuts,'exception cuts',strict,'stricter late reads',report.refused.length,'refusals');
