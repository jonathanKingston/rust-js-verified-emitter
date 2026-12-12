// Focused differential for the original private load root. The shared
// module is a fresh opt-in CLI output. The production control uses the
// unmodified public mount with a recording host and an empty location hash.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {copyFileSync, mkdirSync, readFileSync, writeFileSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, source, bindings, dist, output, tsc] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(output);
const file = name => join(output, name);
const write = (name, body) => writeFileSync(file(name), body, {flag:'wx'});
function checked(command, args, input, label) {
  const result = spawnSync(command, args, {input, encoding:'utf8', timeout:90_000});
  if (result.status !== 0) console.error(result.stdout, result.stderr);
  requireProcessSuccess(result, label);
  return result.stdout;
}
write('roots.json',JSON.stringify({
  roots:['load'], exports:[{name:'load',function:0}], boundary:'checked_rust_scalars',
}));
for (const name of ['shared','repeat']) {
  checked(emitter,['llbc',source,file('roots.json'),file(name+'.mjs'),
    '--host-bindings',bindings,'--wire-views'],undefined,name);
}
for (const ext of ['mjs','d.mts']) {
  assert.deepEqual(readFileSync(file('shared.'+ext)),readFileSync(file('repeat.'+ext)));
  copyFileSync(join(dist,'todo-dom.'+ext),file('production.'+ext));
}
write('consumer.mts',`
import {load} from './shared.mjs';
import {mount} from './production.mjs';
const same: ReturnType<typeof mount>['model'] = load();
const other: ReturnType<typeof load> = mount().model;
// @ts-expect-error the storage reader does not receive a caller-supplied string
load('{}');
// @ts-expect-error filter must remain a valid Rust discriminant
other.filter = 3;
void [same, other];
`);
checked(process.execPath,[tsc,'--strict','--noEmit','--target','es2024','--module','nodenext',
  file('consumer.mts')],undefined,'revised load TypeScript');
copyFileSync(join(dist,'scalar.mjs'),file('scalar.mjs'));
write('dom-checked.mjs',`
export * from ${JSON.stringify(pathToFileURL(join(dist,'dom-checked.mjs')).href)};
export const dom_local_storage = () => globalThis.storage();
export const dom_storage_get_item = (...args) => globalThis.getItem(...args);
const ok = () => ({ok:undefined});
const skip = () => {};
export const dom_query = () => ({ok:1}), dom_create = dom_query;
export const dom_first_child = () => 0, dom_event_function = () => 2;
export const dom_hash = () => ({ok:''}), dom_text_eq = (a,b) => a === b;
export {ok as dom_append, ok as dom_attribute, ok as dom_focus, ok as dom_add_event_listener,
  skip as dom_html, skip as dom_hidden, skip as dom_number_text, skip as dom_set_checked,
  skip as dom_text, skip as dom_id};
`);
const shared = await import(pathToFileURL(file('shared.mjs')));
const production = await import(pathToFileURL(file('production.mjs')));
assert.deepEqual(Object.keys(shared), ['load']);
const task = (id, title='row') => ({id,completed:id%2===0,title});
const snapshot = (tasks=[],next_id=tasks.length+1,version=1) => JSON.stringify({version,next_id,tasks});
const first = snapshot([task(1)]);
const cases = [
  '', 'null', '{}', '[]', '💡', ' '+first, first+'!', first.slice(0,-1), first+'\0',
  snapshot(), snapshot([],0), snapshot([],1,2), snapshot([task(0)]), snapshot([task(1)],1),
  snapshot([task(1),task(1)]), snapshot([task(2),task(1)]), snapshot([task(1,' \t\u3000')]),
  snapshot([task(1,'\u0085a\u0085'),task(3,'\ufeffb\ufeff')],5),
  snapshot([task(4294967294)],4294967295), first.replace(':1,',':01,'),
  first.replace('false','False'), first.replace('"row"','"\\uD800"'),
  first.replace('"row"','"\\q"'), first.replace('"row"','"raw\ncontrol"'),
  first.replace('"next_id":2','"next_id":4294967296'),
  first.replace('}]','},]'), snapshot(Array.from({length:64},(_,i)=>task(i+1,' '+i+' 🚀 '))),
];
for (const title of ['label', '💡e\u0301', '"\\\n\r\t', '\\\\"', '$&$1', '\0\u0001\u001f', '  a b　']) {
  const valid = snapshot([task(1,title),task(2,'done')]);
  cases.push(valid,valid.slice(0,-4),valid.replace('"completed":true','"completed":null'));
}
checked('rustc',['--edition=2024','tools/revised_load_oracle.rs','-o',file('native')],undefined,'native codec build');
const framed = Buffer.concat(cases.flatMap(text => {
  const data = Buffer.from(text);
  const size = Buffer.alloc(4);
  size.writeUInt32LE(data.length);
  return [size, data];
}));
const rows = checked(file('native'),[],framed,'native storage oracle').trimEnd().split('\n').map(JSON.parse);
assert.equal(rows.length,cases.length);
const empty = {tasks:[], next_id:1,filter:0};
const calls = [[],[37,'todos-rust-llbc']];
const readers = [shared.load,()=>production.mount().model];
function replay(storageResult, textResult, want, count, failure) {
  for (const run of readers) {
    const history=[];
    const reply = value => (...args) => {
      history.push(args);
      if (failure && value===failure) throw value;
      return value;
    };
    globalThis.storage=reply(storageResult);
    globalThis.getItem=reply(textResult);
    if (failure) assert.throws(run,e=>e===failure);
    else assert.deepEqual(run(),want);
    assert.deepEqual(history,calls.slice(0,count));
  }
}
const storage = {ok:37};
for (const [i,text] of cases.entries()) {
  const {tasks,next_id} = rows[i];
  const model = {tasks:tasks.map(({id,completed,title})=>({id,done:completed,title})),next_id,filter:0};
  replay(storage,{ok:{value:text}},model,2);
}
const failure = new Error('storage access');
replay({ok:0},undefined,empty,1);
replay({err:{name:'SecurityError'}},undefined,empty,1);
replay(storage,{ok:null},empty,2);
replay(storage,{err:{name:'QuotaExceededError'}},empty,2);
replay(failure,undefined,null,1,failure);
replay(storage,failure,null,2,failure);
for (const invalid of [{ok:'x'},{ok:{value:'\ud800'}},{err:{name:3}},{ok:null,err:{name:'error'}}]) {
  globalThis.storage=()=>storage;
  globalThis.getItem=()=>invalid;
  assert.throws(shared.load,TypeError);
}
console.log('Revised load passed',cases.length,'native/production histories, six storage outcomes, four malformed host controls, repeat bytes and strict TS.');
