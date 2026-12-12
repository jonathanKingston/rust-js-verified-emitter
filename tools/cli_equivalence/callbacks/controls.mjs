import assert from 'node:assert/strict';
import {mkdirSync,readdirSync} from 'node:fs';
import {join} from 'node:path';
import {callbacks,callbackErrors} from '../../cli_parity/cases.mjs';
import {absent,load,pair,read,refusal,run,save} from '../../cli_parity/checks.mjs';
import {mutations} from './mutations.mjs';

const cast='invalid callback FnDef constant, bound identity or reification';
const regions='external removal requires exact in-scope receiver and call regions';
const escape='callback pointer escapes its single-use scope';
const body='expected a checked word update and optional event field write';
const complete='named callbacks require the complete constructor and handle projection';
const badPolicy='unapproved named callback authority';
const mismatch='production bindings disagree with named callback authority';
const reasons={
  'wrong-state':'host parameter of host_event_function: host callback state export must return a closed local record',
  'hidden-target':complete,
  'unsafe-target':'callback path requires safe local named Rust functions',
  'wrong-receiver':'callback signature and structured body disagree',
  'late-bound':'callback path requires only the declared late-bound regions',
  'host-region':'host parameter of host_timer_function: host callback receiver differs from its bound state record',
  'wrong-item':cast,'both-item-ids':'named callback target differs from its checked pointer signature',
  'unbound-cast':cast,'copy-trait':'callback helper must copy its exact input',
  escape,'wrong-call':'callback call disagrees with its callee','after-drop':escape,
  'missing-cleanup':'external removal requires the original closed while/remove body',
  'unwind-target':'unexpected callback call cleanup',
  'moved-drop':'external removal refuses altered or effectful unwind',
  'fresh-vector':'unknown callback declaration 999',
  'capture-field':regions,reborrow:regions,'wrong-push':'unknown callback declaration 999',
  'wrong-operand':body,'wrong-write':body,'late-read':body,
  'extra-effect':'ordered removal requires the original straight-line loans and calls',
  accessor:'expected the declared handle projection','borrow-lifetime':regions,
  'not-fresh':'expected a fresh word record with one trailing handle vector',
};
export function controls({dir,build,shared,policy,flags,unit,input}) {
  const folder=join(dir,'controls');
  mkdirSync(folder);
  const results={};
  const source=input('host_callbacks-host');
  const table=save(join(folder,'request.json'),callbacks);
  const command=join(build,'strict/scalar-unit-emit');
  function reject(label,reason,{llbc=source,request=table,options=flags,direct=false,manifest=unit}={}) {
    assert(reason,label);
    assert(!Object.hasOwn(results,label));
    const js=join(folder,label+'.mjs');
    absent(pair(js));
    const argv=direct?['llbc',llbc,manifest,js,...options]:[llbc,js,request,...options];
    const result=run(direct?command:shared,argv,{PATH:''});
    refusal(result,label,(direct?'scalar unit refused: ':'LLBC emission failed: ')+reason,pair(js));
    results[label]=reason;
  }
  const variants=mutations(load(source));
  assert.deepEqual(variants.map(([key])=>key).sort(),Object.keys(reasons).sort());
  for(const [id,tree] of variants) {
    const llbc=save(join(folder,id+'.llbc'),JSON.stringify(tree));
    reject(id,reasons[id],{llbc});
    reject('direct-'+id,reasons[id],{llbc,direct:true});
  }
  reject('closure',complete,{llbc:input('closure_callback-host')});
  reject('no-policy','explicit external host authority required',{options:[]});
  reject('no-flag','explicit external host authority required',{options:flags.slice(0,2)});
  reject('ordinary-external','unapproved external host table',{options:['--host-bindings',policy,'--wire-views','--external-views']});
  reject('direct-dom','registration requires the original fresh state constructor',
    {direct:true,options:['--host-bindings',policy,'--wire-views','--external-views']});
  for(const [id,change] of [...callbackErrors,
    ['wrong-path',b=>b.imports.host_event_function[0]='./unapproved.mjs'],
    ['wrong-alias',b=>b.imports.host_timer_function[1]='other'],
    ['wrong-handle',b=>b.host_signatures.host_timer_function[1]='u32'],
    ['extra',b=>b.imports.stale=['./extra.mjs','extra']],
  ]) {
    const data=structuredClone(callbacks);
    change(data);
    const request=save(join(folder,id+'.json'),data);
    reject(id,mismatch,{request});
    const options=['--host-bindings',request,'--named-callbacks'];
    reject('self-'+id,badPolicy,{request,options});
    reject('direct-'+id,badPolicy,{direct:true,options});
  }
  reject('self-issued',badPolicy,{options:['--host-bindings',table,'--named-callbacks']});
  for (const [id,change,reason] of [
    ['partial',{export_only:['mount']},complete],
    ['missing',{export_only:['mount','missing']},'missing public selection'],
    ['unsafe',{exports:{handle:'then'}},'unsafe then export for dynamic import'],
    ['no-ownership',{owned_collections:false},'expected a single owned module without add-only or hybrid options'],
  ]) reject(id,reason,{request:save(join(folder,id+'.json'),{...callbacks,...change})});
  for(const boundary of ['checked_rust_options','checked_rust_text']) {
    const manifest=save(join(folder,boundary+'.json'),{...load(unit),boundary});
    reject(boundary,'named callbacks require the checked scalar boundary',{direct:true,manifest});
  }
  const selection=load(unit);
  selection.exports[1].function=0;
  reject('exposed-twice','invalid or repeated named callback export',{direct:true,manifest:save(join(folder,'repeated.json'),selection)});
  for(const direct of [false,true]) for(const ix of [0,1]) {
    const label='collision-'+direct+'-'+ix;
    const place=join(folder,label);
    mkdirSync(place);
    const js=join(place,'app.mjs');
    const keep=save(pair(js)[ix],'preserve');
    const args=direct?['llbc',source,unit,js,...flags]:[source,js,table,...flags];
    const result=run(direct?command:shared,args,{PATH:''});
    const reason=keep+': File exists (os error 17)';
    refusal(result,label,(direct?'scalar unit refused: ':'LLBC emission failed: ')+reason,[pair(js)[1-ix]]);
    assert.equal(read(keep),'preserve');
    assert.equal(readdirSync(place).length,1);
    results[label]=reason;
  }
  assert.equal(Object.keys(results).length,98,'review focused callback controls');
  return results;
}
