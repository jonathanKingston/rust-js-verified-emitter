import assert from 'node:assert/strict';
import {join} from 'node:path';
import {mkdirSync,readdirSync} from 'node:fs';
import {absent,load,matchPair,pair,read,refusal,root,run,save,success} from '../cli_parity/checks.mjs';
import {unitUsage} from '../cli_parity/invalid.mjs';
import {external} from './matrix.mjs';
import {escapingIdentity} from '../observable_views/live_payload.mjs';

export function controls({inputs,dir,strict,build,shared,files}) {
  const out=join(dir,'controls');
  mkdirSync(out);
  const controls={rejected:[],io:[],direct:{}};
  const input=name=>join(inputs,name+'.llbc');
  const policy=join(root,'counter-host-bindings.json');
  const common=join(root,'bindings.json');
  const config=(name,obj)=>save(join(out,name+'.json'),obj);
  const check=(name,source,bindings,reason,flags=[])=>{
    const file=join(out,name+'.mjs');
    absent(pair(file));
    refusal(run(shared,[source,file,bindings,...flags],{PATH:''}),name,'LLBC emission failed: '+reason,pair(file));
    controls.rejected.push(name);
  };
  const standard=join(dir,'requests/counter-unit.json');
  const different=config('options-boundary',{...load(standard),boundary:'checked_rust_options'});
  const direct=join(build,'strict/scalar-unit-emit');
  for (const flag of ['--checked-byte-reads','--compact-byte-reads']) {
    for (const [name,frontend,manifest,flags,reason] of [
      ['boundary','llbc',different,[flag],'UnsupportedSignature'],
      ['hosted','llbc',standard,['--host-bindings',policy,flag],unitUsage],
      ['repeated','llbc',standard,[flag,flag],unitUsage],
      ['frontend','aeneas',standard,[flag],unitUsage],
    ]) {
      const id=name+flag;
      const js=join(out,id+'.mjs');
      absent(pair(js));
      refusal(run(direct,[frontend,input('counter'),manifest,js,...flags]),id,
        'scalar unit refused: '+reason,pair(js));
      controls.rejected.push(id);
    }
  }
  const unused='unused shared rename, import or host authority';
  const copy=config('different-name',read(common));
  const renamed=join(out,'project.mjs');
  assert.equal(success(run(shared,[input('counter'),renamed,copy],{PATH:''}),'renamed project map'),'');
  matchPair(renamed,files.counter.after);
  check('private-rename',join(strict,'renamed-private.llbc'),common,unused);
  check('stale-map',input('counter'),config('near-copy',read(common)+' '),unused);
  const mismatch='production imports disagree with static-text authority';
  for (const [id,change] of [
    ['alias',b=>b.imports.format_count[1]='other'],
    ['path',b=>b.imports.set_element_text[0]='./elsewhere.mjs'],
    ['extra',b=>b.imports.extra=['./other.mjs','extra']],
  ]) {
    const b=load(common);
    change(b);
    const bad=config(id,b);
    check(id,input('host'),bad,mismatch,['--host-bindings',policy]);
    check(id+'-counter',input('counter'),bad,unused);
  }
  check('missing-policy',input('host'),common,'explicit checked host authority required');
  check('stale-policy',input('counter'),common,unused,['--host-bindings',policy]);
  check('missing-live',input('todo'),join(root,'todo-bindings.json'),'storage plan refuses public or returned references');
  check('missing-owned',input('result_try'),common,'scalar Core refuses generic calls');
  const live=['--live-payloads'];
  check('live-host',input('host'),common,'live payloads require an unhosted module',live);
  check('live-missing-authority',input('payload_enum'),config('empty',{}),
    'expected a single owned module without add-only or hybrid options',live);
  check('live-invalid-import',input('payload_enum'),config('foreign',{owned_collections:true,
    imports:load(common).imports}),'live payloads require an unhosted module',live);
  const escape=save(join(out,'escape.llbc'),escapingIdentity(load(input('payload_enum'))));
  check('live-escape',escape,common,'live payload function 29: live payload identity cannot escape',live);
  const dom=join(inputs,'revised/dom-bindings.json');
  check('missing-dom',input('revised/todo-dom'),dom,'explicit external host authority required');
  const changed=load(dom);
  changed.callback_state='unmount';
  const unapproved=config('callback',changed);
  check('callback',input('revised/todo-dom'),unapproved,'production bindings disagree with external authority',external(dom));
  check('self',input('revised/todo-dom'),unapproved,'unapproved external host table',external(unapproved));
  for (const [name,key] of [['typed_host','scalar Core refuses statement/effect'],['host_callbacks','storage plan refuses public or returned references']]) {
    const id=name+'-false';
    const js=join(out,id+'.mjs');
    const manifest=join(strict,'manifests/unit-'+id+'.json');
    const policy=join(strict,'manifests/'+id+'.json');
    const externalReason=name==='typed_host'?'external ABI requires an exported witnessed mutable record root'
      :'registration requires the original fresh state constructor';
    const flags=external(policy);
    for (const [count,reason] of [[2,key],[3,key],[4,externalReason]]) {
      const args=['llbc',input(name),manifest,js,...flags.slice(0,count)];
      refusal(run(join(build,'strict/scalar-unit-emit'),args),name,'scalar unit refused: '+reason,pair(js));
    }
    controls.direct[name]={primitive:key,wire:key,external:externalReason};
  }
  for (const [name,reason] of [
    ['duplicate-signatures','shared bindings JSON: duplicate binding symbol at line 1 column 52'],
    ['duplicate-imports','shared bindings JSON: duplicate binding symbol at line 1 column 52'],
    ['dynamic-import','unsafe then export for dynamic import'],
    ['partial-core','missing public selection'],
    ['partial-add','add-only requires a complete unhosted module'],
  ]) check(name,input('counter'),join(strict,'manifests',name+'.json'),reason);

  const args=(first,last)=>[input('counter'),first,common,'--with',input('host'),last,'--host-bindings',policy];
  const a=join(out,'counter.mjs'),b=join(out,'host.mjs');
  assert.equal(success(run(shared,args(a,b),{PATH:''}),'paired command'),'');
  matchPair(a,files.counter.after);
  matchPair(b,files.host.after);
  for (const item of ['counter.mjs','counter.d.mts','host.mjs','host.d.mts','same-path']) {
    const folder=join(out,'collision-'+item);
    mkdirSync(folder);
    const first=join(folder,'counter.mjs'),same=item==='same-path';
    const last=same?first:join(folder,'host.mjs');
    const preserve=same?pair(first)[1]:save(join(folder,item),'preserve');
    const remaining=[...new Set([...pair(first),...pair(last)])].filter(p=>same||p!==preserve);
    absent(remaining);
    refusal(run(shared,args(first,last),{PATH:''}),item,'LLBC emission failed: '+preserve+': File exists (os error 17)',remaining);
    assert.deepEqual(readdirSync(folder),same?[]:[item]);
    if (!same) assert.equal(read(preserve),'preserve');
    controls.io.push(item);
  }
  return controls;
}
