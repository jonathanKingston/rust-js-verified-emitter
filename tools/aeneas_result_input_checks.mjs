// Node and Chromium share the exact public-call histories.
export const suites={
  result_inputs:['selected','error_flag','either','accepted'],
  returned_results:['flip','reverse','recover'],
};
function equal(a,b){
  if(JSON.stringify(a)!==JSON.stringify(b))throw Error(JSON.stringify({a,b}));
}
function word(name,key){
  if(name==='either')return true;
  return (name==='accepted'||name==='reverse')===(key==='err');
}
function observes(name,key){
  if(name==='error_flag')return key==='err';
  return key==='ok'||['either','flip','reverse'].includes(name);
}
function history(fn,name,key,flip,cut=0){
  const trace=[],signal={};
  let active=key,reads=0;
  const step=(...site)=>{trace.push(site);if(trace.length===cut)throw signal;};
  const guard=word(name,key)?3:1;
  const input=new Proxy({[key]:true},{
    ownKeys(t){step('keys');return Reflect.ownKeys(t);},
    getOwnPropertyDescriptor(t,k){step('own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){
      step('read',k);equal(k,active);
      const value=word(name,k)?19+reads:reads%2===0;
      if(++reads===guard&&flip){
        delete t[k];active=k==='ok'?'err':'ok';t[active]=true;
        step('nested',fn({[active]:word(name,active)?41:false},12));
      }
      return value;
    },
  });
  let result;
  try{result=fn(input,23);}
  catch(e){if(e!==signal)throw e;result='injected';}
  if(cut)equal(result,'injected');
  else equal(reads,guard+Number(observes(name,active)));
  return {result,trace,active};
}

export function checkInputs(suite,reference,api){
  let histories=0,cuts=0,invalid=0;
  for(const name of suites[suite]){
    function refuse(input,y=0,failure=TypeError,message='Invalid Rust value'){
      for(const fn of [reference[name],api[name]]){
        try{fn(input,y);}
        catch(e){if(e.constructor!==failure||e.message!==message)throw e;continue;}
        throw Error('Invalid result admitted');
      }
      invalid++;
    }
    for(const arg of [null,[],{},0,Object.create({ok:1}),{ok:1,err:false},{other:false}])refuse(arg);
    for(const key of ['ok','err']){
      for(const bad of word(name,key)?[false,-1,2**32,1n,NaN,Infinity,0.5]:[undefined,0,1n,'true',null])
        refuse({[key]:bad});
      for(const flip of [false,true]){
        const left=history(reference[name],name,key,flip);
        equal(history(api[name],name,key,flip),left);
        histories++;
        for(let i=1;i<=left.trace.length;i++){
          const interrupted=history(reference[name],name,key,flip,i);
          equal(interrupted.trace,left.trace.slice(0,i));
          equal(history(api[name],name,key,flip,i),interrupted);
          cuts++;
        }
      }
      if(suite==='returned_results'){
        const arg=Object.freeze({[key]:word(name,key)?1:false});
        const result=api[name](arg,7);
        if(result===arg||result===api[name](arg,7))throw Error('Result must be fresh');
      }
    }
    if(name==='recover'){
      refuse({},-1);
      refuse({err:true},-1,RangeError,'Expected a Rust u32');
    }
    if(name==='selected'&&!Object.is(api.selected({ok:-0}),-0))throw Error('lost signed zero');
  }
  return {histories,cuts,invalid};
}

export function nativeCases(suite,api,rows){
  const returned=suite==='returned_results';
  equal(rows.length,returned?48:12);
  for(const [x,b,...tail] of rows){
    const y=returned?tail.shift():undefined;
    const actual=suites[suite].flatMap(name=>['ok','err'].map(key=>{
      const arg=Object.freeze({[key]:word(name,key)?x:b});
      return name==='recover'?api[name](arg,y):api[name](arg);
    }));
    equal(actual,tail);
  }
  return rows.length*suites[suite].length*2;
}
