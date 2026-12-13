// Compare every prefix of an observable interaction, including partial
// splice writes. Build fresh aliased objects for each run and inject the
// very same error identity at each read, descriptor, write or delete.
import assert from 'node:assert/strict';

function execute(api, method, id, changing, stop) {
  const thrown = new Error('injected');
  const trace = [];
  function log(...op) {
    trace.push(op);
    if (trace.length === stop) throw thrown;
  }
  function view(name, target) {
    return new Proxy(target, {
      get(t,k) { log(name,'get',String(k)); return t[k]; },
      has(t,k) { log(name,'has',String(k)); return k in t; },
      getOwnPropertyDescriptor(t,k) {
        log(name,'own',String(k));
        return Reflect.getOwnPropertyDescriptor(t,k);
      },
      set(t,k,v) { log(name,'set',String(k)); return Reflect.set(t,k,v); },
      deleteProperty(t,k) { log(name,'delete',String(k)); return Reflect.deleteProperty(t,k); },
    });
  }
  const records = [
    {id:1, done:true, title:'🌑'}, {id:2, done:false, title:'two'},
    {id:2, done:true, title:'second'}, {id:0xffffffff,done:true,title:'\0'},
  ];
  const rows = records.map((t,i)=>view('row'+i,t));
  const array = [rows[0],rows[1],rows[2],rows[1],rows[3]];
  const vector = view('rows',array);
  const replacement = view('other',[rows[2]]);
  let reads = 0;
  const model = view('model',{get tasks() {
    return ++reads === 1 && changing ? replacement : vector;
  }});
  let result;
  try {
    result = method === 'clear_completed' ? api[method](model) : api[method](model,id);
  } catch (e) {
    if (e !== thrown) throw e;
    result = 'threw';
  }
  if (stop !== undefined) assert.equal(result,'threw');
  return {result,trace,records,rows:array.map(row=>rows.indexOf(row))};
}

export function compare(before,after,names) {
  let histories=0, cuts=0;
  for (const method of names) {
    const ids=method==='clear_completed' ? [null] : [2,0xffffffff,7];
    for (const id of ids) for (const changing of [false,true]) {
      const run=(api,stop)=>execute(api,method,id,changing,stop);
      const expected=run(before);
      assert.equal(expected.result,id!==7);
      assert.deepEqual(run(after),expected,method);
      histories++;
      for(let n=1;n<=expected.trace.length;n++) {
        assert.deepEqual(run(after,n),run(before,n),method+' throw at '+n);
        cuts++;
      }
    }
  }
  return {histories,cuts};
}
