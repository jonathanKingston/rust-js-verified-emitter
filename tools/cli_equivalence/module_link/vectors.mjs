import assert from 'node:assert/strict';

function probes() {
  const row={tag:22,active:true};
  const max=0xffffffff,min=-0x80000000;
  const second={tag:3,active:false};
  const limit={tag:max,active:false};
  const text=[[' old 🙂old  '],[''],['é\u2003']];
  return {
    lookup:[[[0,max],1],[[1],max]], at:[[[0,2],1],[[],0]], shared:[[[max]],[[]]],
    drop_item:[[[5,7]],[[]]],transfer:[[[1,2]],[[]]],put:[[[false],true],[[],false]],
    bit:[[[false]],[[]]],nested:[[[[4]]],[[[]]],[[]]],take:[[[4,9]],[[]]],
    pass:text,keep:text,is_empty:text,change:text,norm:text,
    opt:[[null],[{value:row}]],build:[[0,false],[max,true]],tags:[[[row]],[[]]],
    add:[[[],max],[[row],4]],flag:[[{ok:4},1],[{err:false},max],[{ok:max},1]],
    check:[[{ok:undefined}],[{err:max}]],
    one:[[row,second],[row,row],[limit,second]],flip:[[row],[second]],by_ref:[[row,1],[limit,1]],
    toggle:[[row,false],[second,true]],addr:[[row,second],[limit,row]],inc:[[row],[limit]],
    either:[[null,null],[null,{value:true}],[{value:false},{value:true}]],
    oi:[[null],[{value:min}],[{value:18}]],of:[[null],[{value:NaN}],[{value:-0}],[{value:-Infinity}]],
    x:[[min],[0],[1],[0x7fffffff]],rem:[[-0,2],[-4,2],[1,0],[5.25,1.5],[Infinity,1]],
    neg:[[min],[0],[-6]],shift:[[-1,31],[min,3],[4,32]],uns:[[max,32],[max,1],[max,max]],
    div:[[min,-1],[5,0],[-4,2],[13,-4]],fun:[[false],[true]],
  };
}
const calls={...probes(),plus:[[0],[0xfffffffe],[0xffffffff]],source:[[0,1],[2,0xffffffff]]};
function observe(fn,values) {
  const args=structuredClone(values);
  let result;
  try {
    result=fn(...args);
  } catch(e) {
    assert(e instanceof Error);
    return {args,failure:[e.name,e.message]};
  }
  return {args,result,alias:args.findIndex(v=>typeof v==='object'&&v!==null&&Object.is(v,result))};
}

export {calls, observe};
