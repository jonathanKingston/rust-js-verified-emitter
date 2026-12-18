// Shared Node and Chromium observations. The comparison includes writes
// already performed when the receiver or a method result throws.
function check(ok,label){if(!ok)throw Error(label)}
function same(a,b,label){check(JSON.stringify(a)===JSON.stringify(b),label)}

function observe(fn,push,mode,stop=0){
  const log=[],fault={};
  const first={enabled:true,position:21},second={enabled:false,position:3};
  const items=push?[8,4]:[first,second];
  const id=v=>v===first?'first':v===second?'second':typeof v==='number'?v:'other';
  let lengths=0,nested=false;
  const point=(...event)=>{log.push(event);if(log.length===stop)throw fault};
  const receiver=new Proxy(items,{
    get(a,k,r){
      point('get',String(k));
      if(k==='length'&&++lengths===4&&mode==='shrink')return 0;
      if(k==='push')return function(value){
        check(this===receiver,'push receiver');
        point('push',value);a.push(value);point('pushed');
      };
      if(k==='splice'){
        if(mode==='reenter'&&!nested){
          nested=true;
          const removed=push?fn(receiver,77):fn(receiver);
          check(removed===(push?8:first),'nested result');
          point('resumed',id(removed));
        }
        return function(rank,count){
          check(this===receiver&&rank===0&&count===1,'splice receiver or arguments');
          point('splice',rank,count);
          const result=a.splice(rank,count);point('spliced');
          return {get 0(){point('returned',id(result[0]));return result[0]}};
        };
      }
      if(!push&&(k==='0'||k==='1')&&a[k])return new Proxy(a[k],{
        getOwnPropertyDescriptor(t,p){point('own',k,p);return Reflect.getOwnPropertyDescriptor(t,p)},
        get(t,p){point('field',k,p);return t[p]}
      });
      return Reflect.get(a,k,r);
    }
  });
  let outcome;
  try{outcome=['ok',id(push?fn(receiver,99):fn(receiver))]}
  catch(error){outcome=error===fault?['injected']:[error.name,error.message]}
  return {log,outcome,items:items.map(id)};
}

export function removalChecks(key,legacy,llbc,aeneas){
  check(key==='pushFront'||key==='rowFront','unexpected removal case');
  const push=key==='pushFront';
  const [before,...after]=[legacy,llbc,aeneas].map(m=>push?m.update:m.front);
  const count={histories:0,cuts:0,invalid:0,boundary:0};
  for(const mode of ['normal','shrink','reenter']){
    const want=observe(before,push,mode);
    const nested=mode==='reenter';
    same(want.outcome,mode==='shrink'?['Error','Rust panic']:
      ['ok',push?(nested?4:8):(nested?'second':'first')],'reference return');
    same(want.items,mode==='shrink'?(push?[8,4,99]:['first','second']):
      nested?(push?[99,77]:[]):(push?[4,99]:['second']),'reference remainder');
    for(const fn of after)same(observe(fn,push,mode),want,'live removal');
    count.histories++;
    for(let i=1;i<=want.log.length;i++){
      const prefix=observe(before,push,mode,i);
      same(prefix.outcome,['injected'],'thrown value identity');
      same(prefix.log,want.log.slice(0,i),'exception prefix');
      for(const fn of after)same(observe(fn,push,mode,i),prefix,'partial removal');
      count.cuts++;
    }
  }
  for(const fn of [before,...after]){
    const empty=[];
    if(push){
      check(Object.is(fn(empty,-0),-0)&&empty.length===0,'negative zero update');
    }else{
      let outcome;try{fn(empty)}catch(e){outcome=[e.name,e.message]}
      same(outcome,['Error','Rust panic'],'empty removal');
      const row=Object.freeze({enabled:false,position:0xffffffff});
      const both=[row,row];
      check(fn(both)===row&&both.length===1&&both[0]===row,'duplicate row identity');
    }
  }
  count.boundary=push?1:2;
  const cases=push?[[null,1],[[true],0],[[1],-1],[[1],1n],[[1],2**32],[[NaN],1]]:
    [[null],[[null]],[[{enabled:true}]],[[{enabled:0,position:2}]],[[{enabled:false,position:-1}]]];
  for(const args of cases){
    function run(fn){
      const copy=structuredClone(args);
      try{fn(...copy)}catch(e){return [e.name,e.message,copy[0]]}
      throw Error('accepted malformed removal');
    }
    const expected=run(before);
    check(['TypeError','RangeError'].includes(expected[0]),'invalid input category');
    same(expected[2],args[0],'mutated invalid input');
    for(const fn of after)same(run(fn),expected,'invalid removal');
    count.invalid++;
  }
  return count;
}
