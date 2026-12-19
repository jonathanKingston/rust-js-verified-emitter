// Exercise the opt-in entry against the independent production oracle.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {absent, Contracts, matchPair, moduleAt, pair, read, run, save, success}
  from '../cli_parity/checks.mjs';

const [bundle, work, build, dir] = process.argv.slice(2).map(p => resolve(p));
mkdirSync(dir);
const file = name => join(dir, name);
const cli = join(build, 'strict/llbc-emit-js');
const packaged = join(build, 'package/llbc-emit-js-shared');
const oracle = join(work, 'target-reference/debug/llbc-emit-js');
const config = save(file('bindings.json'), {});
const flag = '--legacy-scalar';
function extract(name, source) {
  const llbc = file(name+'.llbc');
  success(run(join(bundle,'charon'), ['rustc','--preset=aeneas','--sysroot=default',
    '--no-dedup-serialized-ast','--dest-file='+llbc,'--','--crate-type=lib','--edition=2024',
    '--out-dir='+dir,'-C','overflow-checks=on',save(file(name+'.rs'),source)]), name);
  return llbc;
}
const source = extract('sample',
  'pub fn margin(x: u32, y: u32) -> u32 { if x < y { 0 } else { (x - y) + 1 } }');
function emit(name, bin, prefix, ...options) {
  const js = file(name+'.mjs');
  success(run(bin,[...prefix,source,js,config,...options],{PATH:''}),name);
  return js;
}
const old = emit('oracle',oracle,[]);
const plain = emit('plain',packaged,[]);
const linked = emit('linked',packaged,[],flag);
matchPair(linked,emit('adapter',cli,['--shared'],flag));
assert.equal(read(pair(plain)[1]),read(pair(linked)[1]));
assert.doesNotMatch(read(plain),/scalar\.mjs/);
assert.deepEqual([...read(linked).matchAll(/import \{ (\w+) as [\w$]+ \} from "\.\/scalar\.mjs";/g)]
  .map(m=>m[1]), ['addU32','subU32','ltU32','gtU32']);
copyFileSync(join(work,'inputs/scalar.mjs'),file('scalar.mjs'));
const types = new Contracts(dir);
types.compare(await types.surface(old,['margin']),await types.surface(linked,['margin']),{margin:'margin'});
types.check();
for (const js of [old,plain,linked]) {
  const {margin} = await moduleAt(js);
  assert.equal(margin(8,3),6);
  assert.equal(margin(1,2),0);
  assert.throws(()=>margin(0xffffffff,0),/^Error: Rust panic$/);
  assert.throws(()=>margin(-1,0),/^RangeError: Expected a Rust u32$/);
}

// Fresh provider URLs isolate linking, failed evaluation and live calls.
const provider = `
  const t = globalThis.trace;
  t.push("init");
  export let subU32 = () => 0;
  export function ltU32(x,y) {
    t.push("lt");
    subU32 = () => { t.push("sub"); return 41; };
    return x < y;
  }
  export function addU32(x,y) { t.push("add"); return x+y; }
  export const gtU32 = () => false;
`;
for (const [id,js] of Object.entries({old,linked,plain})) {
  for (const mode of ['missing','unnamed','throw','call','live']) {
    const path = file(id+'-'+mode);
    mkdirSync(path);
    const entry = join(path,'entry.mjs');
    copyFileSync(js,entry);
    const trace = globalThis.trace = [];
    if (mode !== 'missing') save(join(path,'scalar.mjs'),
      mode === 'unnamed' ? provider.replace('export const gtU32','const gtU32') :
      mode === 'throw' ? provider+'throw globalThis.trace;' :
      mode === 'call' ? provider.replace('return 41;', 'throw t;') : provider);
    if (js === plain) {
      assert.equal((await moduleAt(entry)).margin(8,3),6);
      assert.deepEqual(trace,[]);
    } else if (mode === 'missing') {
      await assert.rejects(moduleAt(entry),{code:'ERR_MODULE_NOT_FOUND'});
    } else if (mode === 'unnamed') {
      await assert.rejects(moduleAt(entry),{name:'SyntaxError',message:/gtU32/});
      assert.deepEqual(trace,[]);
    } else if (mode === 'throw') {
      for (let i=0;i<2;i++) await assert.rejects(moduleAt(entry),e=>e===trace);
      assert.deepEqual(trace,['init']);
    } else {
      const {margin} = await moduleAt(entry);
      await moduleAt(entry);
      assert.throws(()=>margin(-1,0),RangeError);
      assert.deepEqual(trace,['init']);
      assert.equal(margin(1,2),0);
      if (mode === 'call') {
        assert.throws(()=>margin(8,3),e=>e===trace);
        assert.deepEqual(trace,['init','lt','lt','sub']);
      } else {
        assert.equal(margin(8,3),42);
        assert.deepEqual(trace,['init','lt','lt','sub','add']);
      }
    }
    delete globalThis.trace;
  }
}

// Exercise the other comparison with a provider that disagrees with JS.
const greater = extract('greater','pub fn gt(a:u32,b:u32)->bool { a > b }');
for (const [id,bin,flags] of [['old',oracle,[]],['linked',packaged,[flag]]]) {
  const dir = file(id+'-gt');
  mkdirSync(dir);
  const entry = join(dir,'entry.mjs');
  success(run(bin,[greater,entry,config,...flags]),id);
  save(join(dir,'scalar.mjs'),'export const addU32=0,subU32=0,ltU32=0,gtU32=()=>false;');
  assert.equal((await moduleAt(entry)).gt(3,1),false);
}

function reject(id,input,bindings,reason,flags=[flag],out=file(id+'.mjs')) {
  const result = run(packaged,[input,out,bindings,...flags]);
  assert.equal(result.status,1,id);
  assert.match(result.stderr,reason);
  absent(pair(out));
}
reject('selection',source,save(file('selection.json'),{export_only:['margin']}),/default bindings/);
reject('host',join(work,'inputs/host.llbc'),config,/one unhosted function/);
reject('none',extract('identity','pub fn id(x:u32)->u32 { x }'),config,/UnsupportedSignature/);
reject('ops',extract('product','pub fn f(x:u32)->u32 { x * 2 + 1 }'),config,/UnsupportedOperation/);
reject('profile',source,save(file('profile.json'),{readable_locals:true}),/default bindings/);
reject('imports',source,save(file('imports.json'),{imports:{x:['./other.mjs','f']}}),/default bindings/);
reject('mixed',source,config,/usage:/,[flag,'--host-bindings',config]);
mkdirSync(file('collision'));
reject('self',source,config,/separate entry/,[flag],file('collision/scalar.mjs'));
