// The shared entry is a test-only borrow of the actual writer. The control
// reaches the private function through the original registered submit event.
// Delimit its trace at the first fresh render capture after save returns.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync, writeFileSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {spawnSync} from 'node:child_process';
import {requireProcessSuccess} from './lean_rejection.mjs';

const [fixture, dist, output, tsc] = process.argv.slice(2).map(p=>resolve(p));
mkdirSync(output);
const file = name => join(output, name);
const write = (name, text) => writeFileSync(file(name), text, {flag:'wx'});
for (const ext of ['mjs','d.mts']) {
  copyFileSync(join(fixture, 'shared.'+ext), file('shared.'+ext));
  copyFileSync(join(dist, 'todo-dom.'+ext), file('production.'+ext));
}
copyFileSync(join(dist,'scalar.mjs'),file('scalar.mjs'));
write('consumer.mts',`
import {mount} from './production.mjs';
import {write} from './shared.mjs';
const model=mount().model;
const result:void=write(model);
const accepted:Parameters<typeof write>[0]=model;
const reverse:typeof model=accepted;
// @ts-expect-error model filter is a closed discriminant
write({...model,filter:42});
// @ts-expect-error a Snapshot row has completed instead of done
write({...model,tasks:[{id:1,title:'test',completed:false}]});
void [result,reverse];
`);
const typecheck=spawnSync(process.execPath,[tsc,'--strict','--noEmit','--target','es2024','--module','nodenext',file('consumer.mts')],
  {encoding:'utf8',timeout:90_000});
if(typecheck.status!==0) console.error(typecheck.stdout,typecheck.stderr);
requireProcessSuccess(typecheck,'live writer TypeScript');

write('dom-checked.mjs',`
export * from ${JSON.stringify(pathToFileURL(join(dist,'dom-checked.mjs')).href)};
export const dom_local_storage = () => globalThis.acquire();
export const dom_storage_set_item = (...args) => globalThis.persist(...args);
export const dom_event_function = f => ({raw:globalThis.handlers.push(f)});
export const dom_value = ()=>'added';
export const dom_set_value = () => globalThis.cleared();
const ok = () => ({ok:undefined});
const skip = () => {};
export const dom_query = () => ({ok:1}), dom_create = dom_query;
export const dom_first_child = () => 0;
export const dom_hash = () => ({ok:''}), dom_text_eq = (a,b) => a === b;
export {ok as dom_append, ok as dom_attribute, ok as dom_focus, ok as dom_add_event_listener,
  skip as dom_html, skip as dom_hidden, skip as dom_number_text, skip as dom_set_checked,
  skip as dom_text, skip as dom_id, skip as dom_prevent_default};
`);
const shared=await import(pathToFileURL(file('shared.mjs')));
const production=await import(pathToFileURL(file('production.mjs')));
assert.deepEqual(Object.keys(shared),['write']);
globalThis.handlers=[];
globalThis.acquire=()=>({ok:0});
const mounted=production.mount();
assert.equal(handlers.length,7);
const submit=handlers[0];
const key='todos-rust-llbc';
const title='a\n"\\\0💡$&$1e\u0301';
function observe(legacy, mode, failAt) {
  const history=[];
  let started=false, views=0, captured=0;
  const thrown={}, rendering={};
  function step(...args) {
    history.push(args);
    if (failAt===history.length) throw thrown;
  }
  const row={
    get id(){step('id'); return 4294967294;},
    get done(){step('done'); return true;},
    get title(){step('title'); return title;},
  };
  const model={
    get tasks(){
      if(!started) return [];
      step('tasks');
      const n=++views;
      const data=n===1?[{id:1,done:false,title:'stale'}]:n===2?[row]:[];
      return new Proxy(data,{get(a,k){
        step('vector',n,String(k));
        if(k==='length' && n===1 && mode==='wide')return 2**32;
        return Reflect.get(a,k);
      }});
    },
    get next_id(){if(started)step('next');return 4294967295;},
    filter:0,
  };
  const app={...mounted,model:{tasks:[],next_id:1,filter:0}};
  globalThis.cleared=()=>Object.defineProperty(app,'model',{get(){
    if(++captured===1)return model;
    throw rendering;
  }});
  globalThis.acquire=()=>{
    started=true;
    step('acquire');
    if(mode==='missing')return {ok:0};
    if(mode==='denied')return {err:{name:'SecurityError'}};
    return {ok:37};
  };
  globalThis.persist=(...args)=>{
    step('write',...args);
    return mode==='quota'?{err:{name:'QuotaExceededError'}}:{ok:undefined};
  };
  try {
    if(legacy)submit(app,{raw:27});else shared.write(model);
    assert.equal(legacy,false,'production never reached its fresh render capture');
    assert.equal(failAt,undefined);
  } catch (err) {
    if(failAt)assert.equal(err,thrown);
    else if(legacy)assert.equal(err,rendering);
    else throw err;
  }
  if(legacy)assert.equal(captured,failAt?1:2);
  if(failAt)assert.equal(history.length,failAt);
  return history;
}
const expected=JSON.stringify({version:1,next_id:4294967295,tasks:[{id:4294967294,completed:true,title}]});
let failures=0;
for(const mode of ['ok','wide','quota','missing','denied']){
  const legacy=observe(true,mode);
  assert.deepEqual(observe(false,mode),legacy,mode);
  if(mode==='denied'||mode==='missing')assert.deepEqual(legacy,[['acquire']]);
  else assert.deepEqual(legacy.at(-1),['write',37,key,expected]);
  if(mode==='ok')for(let i=1;i<=legacy.length;i++){
    assert.deepEqual(observe(true,mode,i),legacy.slice(0,i));
    assert.deepEqual(observe(false,mode,i),legacy.slice(0,i));
    failures++;
  }
}
// Malformed *late* data is outside the owned codec domain. It must not
// become a typed Core value or reach storage. This is a refusal check,
// separate from the production comparisons above.
for(const [field,value] of [['id',-1],['id',2**32],['done',1],['title',false],['title','\ud800'],['next_id',0.25]]) {
  let writes=0, reads=0, acquired=false;
  const row={id:1,done:false,title:'valid'};
  const model={tasks:[row],next_id:2,filter:0};
  globalThis.acquire=()=>{
    acquired=true;
    if(field!=='next_id')row[field]=value;
    Object.defineProperty(model,'next_id',{get(){reads++;return field==='next_id'?value:2;}});
    return {ok:37};
  };
  globalThis.persist=()=>{writes++;return {ok:undefined};};
  assert.throws(()=>shared.write(model),err=>err instanceof RangeError||err instanceof TypeError);
  assert.deepEqual([acquired,reads,writes],[true,1,0]);
}
console.log('Revised live writer passed 5 production traces,',failures,'ordered exception prefixes, six late-data controls and strict TS.');
