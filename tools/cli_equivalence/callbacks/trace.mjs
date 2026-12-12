import assert from 'node:assert/strict';

export function other({mount,key},host) {
  host.reset();
  const state=mount();
  assert.deepEqual(host.calls.map(c=>c.kind),['timer','event','event']);
  const [beat,record,again]=host.calls.map(c=>c.handler);
  assert.equal(record,again);
  assert.equal(beat.length,1);
  assert.equal(record.length,2);
  assert.deepEqual(state.entries.map(key),[1,2,3]);
  beat(state); again(state,{raw:21});
  assert.deepEqual([state.beats,state.seen,state.sum],[5,21,13]);
}

export function trace({mount,handle},host,native,shared) {
  const marker=new Error('host failure');
  const isMarker=e=>e===marker;
  const panic=e=>e.constructor===Error&&e.message==='Rust panic';
  const invalid=e=>e.constructor===TypeError&&e.message==='Invalid Rust value';
  const log=[];
  host.reset();
  const a=mount(),b=mount();
  assert.notEqual(a,b);
  assert.notEqual(a.handles,b.handles);
  assert.deepEqual(host.calls.map(c=>c.kind),['event','timer','event','timer']);
  const [click,tick,again,later]=host.calls.map(c=>c.handler);
  assert.equal(click,again); assert.equal(tick,later);
  assert.equal(click.length,2); assert.equal(tick.length,1);
  assert.deepEqual(a.handles.map(handle),[1,2]);
  assert.deepEqual(b.handles.map(handle),[3,4]);
  const rows=[];
  for(let i=0;i<64;i++) {
    const owner=i%3===0?a:b;
    const value=i%4===0?tick(owner):click(owner,{raw:Math.imul(i,0x9e3779b9)>>>0});
    assert.equal(value,undefined);
    rows.push([a.clicks,a.last,a.ticks,b.clicks,b.last,b.ticks].join(' '));
  }
  assert.deepEqual(rows,native);
  for(const state of [null,{},[],Object.create(a),{...a,handles:[null]},{...b,ticks:-1}]) {
    assert.throws(()=>click(state,{get raw(){throw marker}}),invalid);
    assert.throws(()=>tick(state),invalid);
  }
  const pristine=structuredClone(a);
  for(const bad of [null,7,{raw:4.5},{raw:2**32},Object.create({raw:1})]) {
    assert.throws(()=>click(a,bad),invalid);
    assert.throws(()=>handle(bad),invalid);
  }
  assert.deepEqual(a,pristine);
  // Three guard reads, then one late observation, following the first store.
  for(const fail of ['none','clicks','late','last','overflow','reenter']) {
    let n=0;
    const initial=fail==='overflow'?0xffffffff:10;
    const backing={clicks:initial,last:7,ticks:1,handles:[{raw:1}]};
    const events=[];
    const owner=new Proxy(backing,{
      get(t,k){events.push('read '+k); return t[k];},
      set(t,k,v){events.push(['write',k,v]); if(fail===k)throw marker; t[k]=v;return true;},
    });
    const event={get raw(){
      events.push(['event',++n,backing.clicks]);
      if(fail==='late'&&n===4)throw marker;
      if(fail==='reenter'&&n===4)tick(owner);
      return n;
    }};
    const call=()=>click(owner,event);
    if(fail==='overflow')assert.throws(call,panic);
    else if(['clicks','last','late'].includes(fail))assert.throws(call,isMarker);
    else assert.equal(call(),undefined);
    assert.equal(n,['overflow','clicks'].includes(fail)?3:4);
    assert.equal(backing.clicks,['overflow','clicks'].includes(fail)?initial:initial+1);
    assert.equal(backing.last,['none','reenter'].includes(fail)?4:7);
    assert.equal(backing.ticks,fail==='reenter'?2:1);
    log.push({fail,events,backing});
  }
  a.ticks=0xffffffff;
  assert.throws(()=>tick(a),panic);
  assert.equal(a.ticks,0xffffffff);
  // The checked host owns the handle. Do not detach its result or inspect it
  // eagerly. The handle accessor checks the same identity on every call.
  let reads=0;
  const same={get raw(){return ++reads}};
  host.reset(()=>same);
  const state=mount();
  assert.equal(state.handles[0],same); assert.equal(state.handles[1],same);
  assert.equal(reads,0); assert.equal(handle(same),4);
  assert.throws(()=>handle({get raw(){throw marker}}),isMarker);
  tick(state);
  assert.equal(state.ticks,1);
  // The host may reenter with already-published state while installing a
  // different application. No captures are tied to the most recent mount.
  const known={clicks:1,last:0,ticks:0,handles:[]};
  host.reset((kind,h,i)=>{
    if(kind==='event')h(known,{raw:91});else h(known);
    return {raw:i};
  });
  const fresh=mount();
  assert.deepEqual([known.clicks,known.last,known.ticks],[2,91,1]);
  assert.deepEqual([fresh.clicks,fresh.last,fresh.ticks],[0,0,0]);
  for (const at of [1,2]) {
    host.reset((kind,h,i)=>{if(i===at)throw marker;return {raw:i}});
    assert.throws(()=>mount(),isMarker);
    assert.equal(host.calls.length,at);
    assert.equal(host.calls[0].handler,click);
    host.calls[0].handler(known,{raw:93});
  }
  assert.equal(known.clicks,4);
  if(shared) {
    // A late accessor can invalidate the guard. Preserve the committed
    // prefix but refuse to coerce hostile values into an integer.
    let conversions=0;
    const bad={valueOf(){conversions++;return 1}};
    const late=()=>{let i=0;return ()=>++i===4?bad:1;};
    assert.throws(()=>click(known,Object.defineProperty({},'raw',{get:late()})),RangeError);
    assert.equal(known.clicks,5);
    assert.equal(known.last,93);
    assert.throws(()=>handle(Object.defineProperty({},'raw',{get:late()})),RangeError);
    assert.throws(()=>tick(Object.defineProperty({...known},'ticks',{get:late()})),RangeError);
    const handles=new Proxy([],{get(t,k){return k==='length'?bad:t[k]}});
    assert.throws(()=>tick({...known,handles}),invalid);
    assert.equal(conversions,0);
  }
  return log;
}
