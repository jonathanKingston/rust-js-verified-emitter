// A proved upper bound is different from an authorization to skip the
// observable length read performed by the reference indexing helper.
import assert from 'node:assert/strict';
import {inspect} from 'node:util';

function observe(scan,{lengths=[2],failAt,coerce,mutate,phase=0,headings=0}) {
  const events=[];
  const marker={};
  let reads=0,space=32;
  function record(event) {
    events.push(event);
    if (events.length===failAt) throw marker;
    assert(events.length<=20,'unexpected nontermination');
  }
  const view=Object.create(Uint8Array.prototype,{
    length:{get(){
      record('length');
      const n=lengths[Math.min(reads++,lengths.length-1)];
      if (mutate===reads) space=10;
      if (coerce===reads) return {valueOf(){record('convert');return n}};
      return n;
    }},
    0:{get(){record(0);return 35}},
    1:{get(){record(1);return space}},
  });
  try {return {value:scan(view,phase,headings),events}}
  catch(e) {
    if(e===marker) return {sentinel:true,events};
    if(e.constructor===RangeError) return {range:e.message,events};
    assert.equal(e.constructor,Error);
    assert.equal(e.message,'Rust panic');
    return {panic:true,events};
  }
}

export function checkByteReads(previous,scan,repeated) {
  const order=repeated
    ? ['length','length','length',0,'length','length',1,'length']
    : ['length','length',0,'length',1,'length'];
  let histories=0;
  function compare(options) {
    const before=observe(previous,options),after=observe(scan,options);
    assert.deepEqual(after,before,inspect(options));
    histories++;
    return after;
  }
  assert.deepEqual(compare({}),{value:{phase:2,headings:1},events:order});
  for(const [i] of order.entries()) {
    assert.deepEqual(compare({failAt:i+1}),{sentinel:true,events:order.slice(0,i+1)});
  }
  const overflow=0xffffffff;
  assert.deepEqual(compare({headings:overflow,failAt:order.length}),
    {panic:true,events:order.slice(0,-1)});
  assert.deepEqual(compare({headings:overflow,failAt:order.length-1}),
    {sentinel:true,events:order.slice(0,-1)});
  assert.deepEqual(compare({phase:-1,headings:-1,failAt:1}),{sentinel:true,events:['length']});
  assert.equal(compare({headings:-1,failAt:2}).events.length,1);
  const shrinking=compare({lengths:[2,2,0]});
  if (repeated) assert.deepEqual(shrinking,{panic:true,events:['length','length','length']});
  else assert.deepEqual(shrinking,{value:{phase:1,headings:0},events:['length','length',0,'length']});
  for (const lengths of [[2,2,2,0],[2,2,2,2,2,1],[2,2,2,2,2,2,0],
    [2,'2',0],[2,NaN],[2,-1],[2,2,NaN,0],[2,2,0n],[2,2,2n,0]]) compare({lengths});
  for (const point of [2,3,4,5]) {
    compare({mutate:point});
    compare({coerce:point});
    compare({coerce:point,lengths:[2,2,0]});
  }
  return {histories,shrinking};
}

// Cover effects before the guard, intervening comparisons and indexing
// through a different receiver. Both local flags alone do not authorize
// eliding an observation.
export function checkGuardReads(prior,current) {
  const original=prior.guard_order??prior.scan;
  const next=current.guard_order??current.scan;
  let histories=0;
  function compare(a,b,options) {
    const result=observe(b,options);
    assert.deepEqual(result,observe(a,options),inspect(options));
    histories++;
    return result;
  }
  const order=['length','length','length',0,'length','length',1,'length'];
  assert.deepEqual(compare(original,next,{}).events,order);
  assert.deepEqual(compare(original,next,{lengths:[2,2,0]}),
    {panic:true,events:['length','length','length']});
  for(const [i] of order.entries()) {
    assert.deepEqual(compare(original,next,{failAt:i+1}),
      {sentinel:true,events:order.slice(0,i+1)});
  }
  for(const args of [{phase:0xffffffff},{headings:0xffffffff},{mutate:3},{coerce:3},
      {lengths:[2,2,2,2,1]},{lengths:[2,2,0n]},{lengths:[2,NaN]}]) {
    compare(original,next,args);
  }
  if (prior.other_slice) {
    // Use a fresh independent view and then pass the same object twice.
    for (const alias of [false,true]) {
      const adapt=fn=>view=>fn(alias?view:Uint8Array.of(1,2),view);
      for(const args of [{},{lengths:[2,0]},{lengths:[2,2,0]},{failAt:3},{mutate:3}]) {
        compare(adapt(prior.other_slice),adapt(current.other_slice),args);
      }
    }
  }
  return histories;
}
