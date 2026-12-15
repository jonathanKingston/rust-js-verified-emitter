import assert from 'node:assert/strict';

// The method mutates and returns a different array. During a lookup
// even test instrumentation must avoid using Array.prototype.push.
export function observe(fn,args,expected,mode,cut=-1){
  const original=Object.getOwnPropertyDescriptor(Array.prototype,'push');
  const token={},trace=[];
  let receiver,result,fault,nested;
  const record=(step,object)=>{
    if(!receiver)receiver=object;
    trace[trace.length]=[step,object===receiver,object.length];
    if(trace.length-1===cut)throw token;
  };
  const method=label=>({configurable:true,get(){
    record('get '+label,this);
    return function(item){
      if(mode==='reenter'&&this.length===0){
        Object.defineProperty(Array.prototype,'push',original);
        try{nested=fn(...args);}
        finally{Object.defineProperty(Array.prototype,'push',method('prototype'));}
      }
      const first=trace.length===1;
      if(mode!=='skip'||!first)original.value.call(this,item);
      if(mode==='replace'&&first)Object.defineProperty(this,'push',method('own'));
      record('call '+label+' '+item,this);
      return ['not the receiver'];
    };
  }});
  try{
    Object.defineProperty(Array.prototype,'push',method('prototype'));
    result=fn(...args);
  }catch(e){fault=e;}
  finally{Object.defineProperty(Array.prototype,'push',original);}
  assert(Array.isArray(receiver));
  if(cut>=0)assert.equal(fault,token);
  else{
    assert.equal(fault,undefined);
    assert.equal(result,receiver);
  }
  if(mode==='reenter'){
    assert.notEqual(nested,receiver);
    assert.deepEqual(nested,expected);
  }
  const count=cut<0?2*expected.length:cut+1;
  assert.equal(trace.length,count);
  const contents=[];
  for(let i=0;i<count;i++){
    const item=expected[Math.floor(i/2)];
    const label=mode==='replace'&&i>=2?'own':'prototype';
    if(i%2&&!(mode==='skip'&&i===1))contents.push(item);
    assert.deepEqual(trace[i],[i%2?'call '+label+' '+item:'get '+label,true,contents.length]);
  }
  assert.deepEqual([...receiver],contents);
  return {trace,contents,threw:fault===token};
}
