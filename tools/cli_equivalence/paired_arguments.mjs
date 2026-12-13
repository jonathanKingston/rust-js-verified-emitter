import assert from 'node:assert/strict';
import {join} from 'node:path';
import {requireKernelFalseClaim} from '../lean_rejection.mjs';
import {read,root,run,save} from '../cli_parity/checks.mjs';
import {verifyReads,flow,receiver,cleanup,call} from './indexed_checks.mjs';

const names=['first','second','both','two'];
const panic={name:'Error',message:'Rust panic'};
const invalid={name:'TypeError',message:'Invalid Rust value'};
const range={name:'RangeError',message:'Expected a Rust u32'};
const max=0xffffffff;
function stable(api,name,rows) {
  const f=api[name];
  for(const [v,i,j,...out] of rows) {
    const [result]=out[names.indexOf(name)], values=[...v];
    const invoke=()=>name==='two'?f(values,i,j):f(values,i);
    if(result===undefined)assert.throws(invoke,panic);
    else assert(Object.is(invoke(),result));
    assert.deepEqual(values,v);
  }
  for(const bad of [undefined,1n,-1,true,1.5,max+1,{valueOf(){assert.fail('coercion')}}]) {
    assert.throws(()=>f([null],bad,0),invalid);
    assert.throws(()=>f([],bad,0),range);
    if(name==='two')assert.throws(()=>f([],0,bad),range);
  }
  if(name==='two')assert.equal(f([11,5,7],-0,0),0);
  return rows.length;
}

function history(api,name,mode,cut) {
  const [left,right]={first:['2','1'],second:['1','2'],both:['2','2'],two:['0','2']}[name];
  const trace=[],fault={};
  const receiver=new Proxy([],{get(_target,key) {
    trace.push(key);
    if(trace.length===cut)throw fault;
    if(key==='length') {
      if(trace.length===1)return 0;
      if(mode==='short-left'||(trace.length===4&&mode==='short-right'))return 0;
      return 3;
    }
    if(trace.length===3)return mode==='trap'?(name==='first'||name==='both'?max:0):7;
    return 3;
  }});
  let result;
  try {result=name==='two'?api.two(receiver,2,0):api[name](receiver,2);}
  catch(e) {
    if(e===fault)result='thrown';
    else {assert.equal(e.name,panic.name);assert.equal(e.message,panic.message);result='panic';}
  }
  const expected=['length','length',...(mode==='short-left'?[]:[left,'length']),
    ...(['short-left','short-right'].includes(mode)?[]:[right])];
  assert.deepEqual(trace,expected.slice(0,cut));
  assert.equal(result,cut?'thrown':mode==='ok'?{first:10,second:4,both:21,two:4}[name]:'panic');
  return {trace,result};
}
function high(api,name,limit,error) {
  const trace=[],left=name==='first'?String(max):'1';
  const receiver=new Proxy([],{get(_target,key){
    trace.push(key);
    if(key==='length'){
      if(trace.length===1)return 0;
      return trace.length===(name==='first'?2:4)?limit:2;
    }
    return trace.length===3?7:1;
  }});
  if(error)assert.throws(()=>api[name](receiver,max),error);
  else assert.equal(api[name](receiver,max),name==='first'?8:6);
  const keys=['length','length',left,'length',name==='first'?'1':String(max)];
  assert.deepEqual(trace,error?keys.slice(0,name==='first'?2:4):keys);
}

const mutations=[
  ['first','formal',flow,(_,s)=>{s[8].Assign[1].Use[0].Copy[0].kind.Local=1;}],
  ['first','copy',flow,(_,s)=>{s[8].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=9999;}],
  ['first','cast',flow,(_,s)=>{s[9].Assign[1].UnaryOp[0].Cast.Scalar.Integer.Unsigned='U32';}],
  ['second','moved',flow,(_,s)=>{s[16].Assign[1].UnaryOp[1].Move.kind.Local=2;}],
  ['second','temporary',call,(_,s)=>{s[18].Call.call.args[1].Move.kind.Local=10;}],
  ['both','stale',call,(_,s)=>{s[24].Call.call.args[1]=s[11].Call.call.args[1];}],
  ['both','release',flow,(_,s)=>{s[26].StorageDead=6;}],
  ['both','witness',flow,(_,s)=>{s[21].Assign[1].Use[0].Copy[1].Untagged.trait_decl_ref.id=9999;}],
  ['two','arity',flow,(_,s)=>{s[21].Assign[1].Use[0].Copy[0].kind.Local=3;}],
  ['two','width',receiver,d=>{d.signature.inputs[1].Untagged.Scalar.Integer.Unsigned='Usize';}],
  ['two','cleanup',cleanup,(_,s)=>{s[11].Call.on_unwind.statements[0].kind.StorageDead=13;}],
  ['two','order',cleanup,(_,s)=>{s[24].Call.on_unwind.statements.splice(1,2,...s[24].Call.on_unwind.statements.slice(1,3).reverse());}],
  ['two','left',flow,(_,s)=>{s[28].Assign[1].BinaryOp[1].Copy[0].kind.Local=9;}],
];
const {report,file,out}=await verifyReads({
  source:'tools/cli_equivalence/paired_arguments.rs',names,stable,history,mutations,
  modes:['ok','short-left','short-right','trap'],nativeRows:48,
  extra(name,width,before,after){
    if(name==='first'||name==='second'){
      for(const api of [before,after])high(api,name,max,panic);
      high(before,name,max+1,null);
      high(after,name,max+1,width==='host'?null:invalid);
    }
  },
});
const model=read(join(root,'proof/LiveWordVectors.lean'));
const forged=save(file('WrongSlot.lean'),model+`
open LiveWordVectors
def size : Step Nat Bool Nat := fun n => (.ok 3,n)
def observe (i : Nat) : Step Nat Bool Nat := fun n => (.ok i,n+1)
def digit (x y : Nat) : Except Bool Nat := .ok (x*10+y)
theorem swapped : (indexedReads size observe true digit [1,2] (.argument 1) (.argument 0)).map (fun f => f 0) = some (.ok 12,2) := by rfl
`);
const log=requireKernelFalseClaim(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,forged]),'wrong captured index');
save(file('WrongSlot.log'),log);
const errors=[...log.matchAll(/WrongSlot\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
assert.match(errors[0][2],/Tactic .rfl. failed/);
assert(read(forged).split('\n')[Number(errors[0][1])-1].startsWith('theorem swapped'));
assert.equal(Object.keys(report.pairs).length,10);
assert.equal(report.native,768);
assert.equal(report.refused.length,26);
assert.equal(report.histories,64);
assert.equal(report.cuts,256);
save(file('report.json'),report);
console.log('Indexed pairs',report.native,'native comparisons',report.histories,'histories',report.cuts,'exception cuts',report.refused.length,'refusals');
