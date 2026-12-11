// Reusable browser assertions for a fresh isolated document/realm.
// Inject the unchanged legacy exports and the already frozen listener control.
// No production code, standard API or default browser assertion is replaced.
export async function checkLegacyAppAbi({
  mount, on_event, unmount, start, dom_query, dom_listen,
  checkDomListenerLifetime,
}) {
  if(document.querySelector('#app')) throw Error('App ABI controls need a fresh isolated document');
const records=[];
const assert=(v,m='assertion failed')=>{if(!v)throw Error(m);};
const same=(a,b,m)=>assert(Object.is(a,b),m);
const throws=(fn,predicate)=>{let caught;try{fn();}catch(e){caught=e;}assert(caught&&predicate(caught),'wrong or absent exception');return {name:caught.name,message:caught.message};};
const plain=()=>({model:{tasks:[],next_id:1,filter:0},editing:null,listeners:[]});
const control=(name,fn)=>{const detail=fn();records.push({name,passed:true,detail});};
const storageKey='todos-rust-llbc',previous=localStorage.getItem(storageKey);
let stop;
try {
  localStorage.removeItem(storageKey);
  const root=document.createElement('div');root.id='app';document.body.append(root);
  let actual, alias, useAlias=false, calls=0;
  const callbackStates=[];
  stop=start(()=>{actual=mount();return actual;},(state,action,handle)=>{
    calls++;callbackStates.push(state);return on_event(useAlias?alias:state,action,handle);
  },state=>{same(state,actual,'unmount App identity');return unmount(state);});
  const model=actual.model,tasks=model.tasks,listeners=actual.listeners;
  control('mount returns caller-visible mutable plain graph',()=>{
    same(Object.getPrototypeOf(actual),Object.prototype);
    same(Object.getPrototypeOf(model),Object.prototype);
    assert(Array.isArray(tasks)&&Array.isArray(listeners));
    same(Object.isFrozen(actual),false);same(Object.isFrozen(model),false);
    same(listeners.length,7);same(actual.editing,null);
    return {ownKeys:Object.keys(actual),modelKeys:Object.keys(model),listenerCount:listeners.length};
  });
  const input=root.querySelector('.new-todo'),form=root.querySelector('form');
  input.value='First';form.requestSubmit();
  const first=tasks[0];
  input.value='Second';form.requestSubmit();
  control('submit preserves outer graph and updates shared aliases',()=>{
    same(actual.model,model);same(model.tasks,tasks);same(actual.listeners,listeners);
    same(tasks[0],first);same(tasks.length,2);same(model.next_id,3);
    assert(callbackStates.every(state=>state===actual));
    return {tasks:tasks.map(t=>({...t})),nextId:model.next_id,callbacks:calls};
  });
  // Public plain structures need no hidden nominal/class brand and no noalias.
  control('public structural admission and SameValue retention',()=>{
    for(const value of [plain(),Object.assign(Object.create({inheritedExtra:1}),plain())]) {
      value.extra={cycle:value};same(on_event(value,99,0,'ignored extra'),undefined);
      same(unmount(value,'ignored extra'),undefined);
    }
    const value=plain(), task={id:-0,done:false,title:'shared'};
    value.model.tasks=[task,task];value.model.next_id=-0;
    same(on_event(value,99,-0),undefined);
    same(value.model.tasks[0],value.model.tasks[1]);same(value.model.next_id,-0);
    return {customPrototypeAccepted:true,extraFieldsIgnored:true,sharedTaskAccepted:true,negativeZeroPreserved:true};
  });
  control('guard ordering, noncoercion and propagated getter failures',()=>{
    const failures=[];
    failures.push(throws(()=>on_event(null,'bad','bad'),e=>e instanceof TypeError&&e.message==='Invalid Rust value'));
    failures.push(throws(()=>on_event(plain(),'bad',0),e=>e instanceof RangeError&&e.message==='Expected a Rust u32'));
    failures.push(throws(()=>on_event(plain(),99,Symbol('bad')),e=>e instanceof RangeError&&e.message==='Expected a Rust u32'));
    let coercions=0;const coercive={valueOf(){coercions++;return 99;},toString(){coercions++;return '99';}};
    throws(()=>on_event(plain(),coercive,0),e=>e instanceof RangeError);same(coercions,0);
    const inherited=Object.create({get model(){throw Error('must not read inherited field');}});
    failures.push(throws(()=>on_event(inherited,99,0),e=>e instanceof TypeError&&e.message==='Invalid Rust value'));
    for(const error of [new TypeError('model getter'),new RangeError('model getter'),new Error('model getter')]) {
      const value=plain();Object.defineProperty(value,'model',{get(){throw error;}});
      failures.push(throws(()=>on_event(value,'bad','bad'),e=>e===error));
    }
    return {failures,coercions};
  });
  control('public guard exact structural read trace',()=>{
    const trace=[];
    const wrap=(value,path)=>new Proxy(value,{
      get(target,key,receiver){if(typeof key==='string')trace.push('get '+path+'.'+key);return Reflect.get(target,key,receiver);},
      getOwnPropertyDescriptor(target,key){trace.push('own '+path+'.'+String(key));return Reflect.getOwnPropertyDescriptor(target,key);},
    });
    const model=wrap({tasks:wrap([],'app.model.tasks'),next_id:1,filter:0},'app.model');
    const value=wrap({model,editing:null,listeners:wrap([],'app.listeners')},'app');
    same(on_event(value,99,0),undefined);
    return {events:trace.slice()};
  });
  // Distinct App outers share nested Model/listeners while editing is per outer.
  actual.editing={value:1};
  alias={model,listeners,editing:{value:2}};useAlias=true;
  const changed=new Promise(resolve=>window.addEventListener('hashchange',resolve,{once:true}));
  location.hash='/active';await changed;useAlias=false;
  control('caller App alias shares nested graph but not outer field slots',()=>{
    same(alias.model,actual.model);same(alias.listeners,actual.listeners);
    same(alias.editing,null);same(actual.editing.value,1);same(model.filter,1);
    return {originalEditing:actual.editing.value,aliasEditing:alias.editing,sharedFilter:model.filter};
  });
  actual.editing=null;
  for(const error of [new TypeError('late model'),new RangeError('late model'),new Error('late model')]) {
    control('editing write retained before '+error.name+' from later getter',()=>{
      const value=plain(),stable=value.model;let editing={value:7},armed=false;
      Object.defineProperty(value,'editing',{get(){return editing;},set(v){editing=v;armed=true;}});
      Object.defineProperty(value,'model',{get(){if(armed)throw error;return stable;}});
      const failure=throws(()=>start(()=>{on_event(value,6,0);return value;},()=>{},()=>{}),e=>e===error);
      same(editing,null);same(armed,true);
      return {failure,editingAfterFailure:editing};
    });
  }
  const beforeStop=calls;
  stop();stop();
  control('normal unmount drains same listener array and repeated stop detaches',()=>{
    same(actual.listeners,listeners);same(listeners.length,0);same(unmount(actual),undefined);
    const event=new Event('submit',{bubbles:true,cancelable:true});
    same(form.dispatchEvent(event),true);same(calls,beforeStop);
    return {listenerLength:0,callbacksAfterStop:calls-beforeStop,repeatedDirectEmptyUnmount:true};
  });stop=undefined;
  control('listener removal retained before later getter failure and finally cleanup',()=>{
    const failure=new TypeError('removed listener raw');let value,first,deliveries=0,unmounts=0;
    const trace=[];
    const stopFailure=start(()=>{
      const firstId=dom_listen(dom_query(0,'#app'),'abi-failure',99);
      const secondId=dom_listen(dom_query(0,'#app'),'abi-failure',99);
      value=plain();first={get raw(){const present=value.listeners.includes(first);trace.push(present?'raw before removal':'raw after removal');if(!present)throw failure;return firstId;}};
      value.listeners.push(first,{raw:secondId});return value;
    },()=>{deliveries++;},state=>{unmounts++;unmount(state);});
    const listeners=value.listeners;
    const caught=throws(stopFailure,e=>e===failure);
    same(value.listeners,listeners);same(listeners.length,1);same(listeners[0].raw,2);
    stopFailure();same(unmounts,1);same(listeners.length,1);
    root.dispatchEvent(new Event('abi-failure'));same(deliveries,0);
    return {failure:caught,trace,remainingListenerIds:listeners.map(l=>l.raw),unmounts,deliveries};
  });
  control('plain App writes survive a later Rust panic from missing required DOM',()=>{
    const value=plain(),model=value.model;value.editing={value:9};
    root.remove();
    try {
      const failure=throws(()=>start(()=>{on_event(value,6,0);return value;},()=>{},()=>{}),
        error=>error instanceof Error&&error.message==='Rust panic');
      same(value.editing,null);same(value.model,model);same(model.filter,1);
      return {failure,editingAfterFailure:value.editing,filterAfterFailure:model.filter,
        scope:'Plain structural input inside checked host scope; task-owned required DOM deliberately absent, no platform API override'};
    } finally { document.body.append(root); }
  });
  control('existing scoped listener queue, isolation and failure cleanup controls',()=>{
    checkDomListenerLifetime({start,dom_query,dom_listen},root);
    return {queueDuringMount:true,sameApp:true,unmountFailure:true,finallyCleanup:true,repeatedStop:true,scopeIsolation:true};
  });
  return {scope:'Legacy public App ABI JavaScript observations; controlled getters/proxies are caller-owned structural/alias tests, not native Rust borrow evidence',records};
} finally {
  try{stop?.();}finally{if(previous===null)localStorage.removeItem(storageKey);else localStorage.setItem(storageKey,previous);}
}

}
