// The pinned IScalar.rem and Rust disagree at MIN % -1. Keep their
// equations separate and require an independent checked Charon witness.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {checkRemainder,expected,inputs} from './aeneas_guarded_rem_checks.mjs';
import {falseClaim,mutateProgramCertificate} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
import {Contracts,absent,hash,load,matchPair,moduleAt,pair,read,refusal,root,save} from './cli_parity/checks.mjs';

assert.equal(process.argv.length,7);
const [stage,bundle,bin,compact,out]=process.argv.slice(2).map(v=>resolve(v));
mkdirSync(out);
const file=n=>join(out,n);
const f=functionalFixture({root,stage,bundle,out,lean:'lean',integrated:true});
const module='SignedRem',namespace='RemSource',mode='--signed-remainder';
const roots=[namespace+'.mod_signed'];
const inventory=read(join(root,'tools/cli_equivalence/inventory/isolated.jsonl')).trim().split('\n').map(JSON.parse);
const rows=inventory.filter(r=>r.name==='numbers_10');
assert.equal(rows.length,1);
const source=save(file('fixture.rs'),rows[0].rust);
f.receipt.extraction=f.extract(module,namespace,source,false,rows[0].name);
const {artifacts,header,llbc,flags}=target64(f,file,module);
const args=(stem,options)=>f.exportArgs(module,roots,stem,options);
const shape='expected an ordered direct signed remainder';
f.refused(f.invoke('unflagged','lean',args('unflagged',[])),
  'unsupported or erased nominal functional type: Aeneas.Std.I32','uncaught exception: ','unflagged',['.json','.lean']);
f.run('export','lean',args('unit',[...flags,mode]));
const doc=file('unit.json'),cert=file('unit.lean'),text=read(cert);
const raw=load(doc),unit=raw.guarded_signed_rem;
assert.deepEqual(raw,{guarded_signed_rem:{source_target:header,version:1,functions:[
  {name:roots[0],parameters:['i32','i32'],result:'i32',body:['signed_rem',['param',0],['param',1]]},
]}});
const kernel=(key,path)=>f.invoke(key,'lean',[...f.kernel,path]);
const positive=kernel('positive',cert);
requireClosedCompletion(positive,text,'signed remainder',1);
const ledgers=[...positive.stdout.matchAll(/'AeneasCallsArtifact\.(\w+)' depends on axioms: \[([^\]]+)\]/g)];
assert.deepEqual(ledgers.map(m=>m[1]),['callee_eq0','source_eq0','checked_eq0','json_matches']);
for (const [,key,list] of ledgers)
  assert.deepEqual(list.split(/,\s*/).sort(),['Classical.choice','Quot.sound','propext'],key);

const counterexample=save(file('Counterexample.lean'),`import SignedRem
import AeneasScalar
open Aeneas Aeneas.Std AeneasScalar
theorem actualMinimum : RemSource.mod_signed ((-2147483648)#i32) ((-1)#i32) = .ok 0#i32 := by rfl
theorem actualChecked : checkedSignedRem ((-2147483648)#i32) ((-1)#i32) = .fail .integerOverflow := by rfl
#print axioms actualMinimum
#print axioms actualChecked
#print axioms guardSignedRem_spec
#print axioms guardSignedRem_agrees
`);
const laws=f.run('counterexample','lean',[...f.kernel,counterexample]);
const names=['actualMinimum','actualChecked','AeneasScalar.guardSignedRem_spec','AeneasScalar.guardSignedRem_agrees'];
const rowsChecked=laws.trim().split('\n');
assert.equal(rowsChecked.length,names.length);
for(const [i,name] of names.entries()) {
  const row=rowsChecked[i];
  if(row==="'"+name+"' does not depend on any axioms") continue;
  const match=/^'([^']+)' depends on axioms: \[([^\]]+)\]$/.exec(row);
  assert.equal(match?.[1],name);
  for(const axiom of match[2].split(/,\s*/)) assert(['Classical.choice','Quot.sound','propext'].includes(axiom),axiom);
}

// A coherent byte witness cannot justify reusing the dividend as divisor.
// Remove the downstream guard theorem to isolate the false source claim.
const wrong=file('wrong');
mkdirSync(wrong);
const altered=structuredClone(raw);
altered.guarded_signed_rem.functions[0].body[2][1]=0;
save(join(wrong,'unit.json'),JSON.stringify(altered));
const forged=mutateProgramCertificate(text,0,'.param 1','.param 0','["param",1]','["param",0]')
  .replace(/^theorem checked_eq0\b[\s\S]*?^#print axioms checked_eq0\n/m,'');
const coherent=forged.replace(/^theorem source_eq0\b[\s\S]*?^#print axioms source_eq0\n/m,'');
requireClosedCompletion(kernel('coherent',save(join(wrong,'Coherent.lean'),coherent)),coherent,
  'changed divisor',1,{kind:'source-excluded',index:0});
const badCall=replaceUnique(text,'calls "RemSource.mod_signed" [Value.signed p0,Value.signed p1] = (do return',
  'calls "RemSource.mod_signed" [Value.signed p0,Value.signed p0] = (do return','changed callee parameter');
const badGuard=replaceUnique(text,'guardSignedRem p0 p1 (evalCalls','guardSignedRem p1 p0 (evalCalls','transposed guard');
for(const [key,body,claim,dir] of [
  ['ChangedDivisor',forged,'source_eq0',wrong],['Stale',text,'json_matches',wrong],
  ['Mismatch',badCall,'callee_eq0',out],['WrongGuard',badGuard,'checked_eq0',out],
]) {
  const path=save(join(dir,key+'.lean'),body);
  falseClaim(kernel(key,path),key,path,claim);
}

const scalar={roots:['mod_signed'],exports:[{name:'mod_signed',function:0}],boundary:'checked_rust_scalars'};
const selection={...scalar,roots,source_artifacts:artifacts};
const spec=save(file('selection.json'),selection),plain=save(file('llbc.json'),scalar);
const emit=join(bin,'scalar-unit-emit');
const signature='missing matching checked Rust remainder';
function reject(key,input,expected,manifest=spec,options=[mode]) {
  const js=file(key+'.mjs');
  absent(pair(js));
  refusal(f.invoke(key,emit,['aeneas',input,manifest,js,...options]),key,'scalar unit refused: '+expected,pair(js));
}
reject('ordinary',doc,'Aeneas scalar JSON: unknown field `guarded_signed_rem`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 21',spec,[]);
reject('bare',save(file('bare.json'),unit),shape);
reject('width',doc,'Aeneas source artifact byte binding mismatch',save(file('stale.json'),
  {...selection,source_artifacts:{...artifacts,lean_module:artifacts.lean_module+' '}}));
reject('absent',doc,'signed remainder requires source_artifacts',save(file('absent.json'),{...scalar,roots}));
reject('boundary',doc,'signed remainder requires one checked scalar export',save(file('text.json'),
  {...selection,boundary:'checked_rust_text'}));
for (const [key,edit] of [
  ['renamed',d=>d.name='Foreign.mod_signed'],['result',d=>d.result='u32'],
  ['parameters',d=>d.parameters[0]='u32'],['dividend',d=>d.body[1][1]=1],
  ['swapped',d=>d.body=['signed_rem',['param',1],['param',0]]],
  ['operation',d=>d.body[0]='signed_div'],['extra',d=>d.body.push(['param',0])],
]) {
  const copy=structuredClone(raw);
  edit(copy.guarded_signed_rem.functions[0]);
  reject(key,save(file(key+'.json'),copy),shape);
}
reject('forged',join(wrong,'unit.json'),shape);

// Update target digests too. Reject coherent replacements of the checked
// operation, its operands and the public declaration supplying the guard.
for(const key of ['division','reversed','nonpublic']) {
  const rust=load(llbc);
  const fn=rust.translated.fun_decls.find(d=>d?.item_meta.name.at(-1)?.Ident?.[0]==='mod_signed');
  const binary=fn.body.Structured.body.statements.map(s=>s.kind.Assign?.[1]?.BinaryOp).find(Boolean);
  assert.deepEqual(binary[0],{Rem:'Panic'});
  if(key==='division') binary[0]={Div:'Panic'};
  if(key==='reversed') [binary[1],binary[2]]=[binary[2],binary[1]];
  if(key==='nonpublic') fn.item_meta.attr_info.public=false;
  const replacement=save(file(key+'.llbc'),rust);
  const forgedUnit=structuredClone(raw);
  Object.assign(forgedUnit.guarded_signed_rem.source_target,{
    llbc_sha256:hash(replacement),llbc_bytes:Buffer.byteLength(read(replacement)),
  });
  reject(key,save(file(key+'.json'),forgedUnit),signature,save(file(key+'-manifest.json'),
    {...selection,source_artifacts:{...artifacts,llbc:read(replacement)}}));
}
const native=file('native');
const driver=save(file('native.rs'),`mod fixture;
use std::io::BufRead;
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for row in std::io::stdin().lock().lines() {
        let line = row.unwrap();
        let (x, y) = line.split_once(' ').unwrap();
        let (x, y) = (x.parse().unwrap(), y.parse().unwrap());
        match std::panic::catch_unwind(|| fixture::mod_signed(x, y)) {
            Ok(v) => println!("{v}"),
            Err(_) => println!("panic"),
        }
    }
}
`);
f.run('native-build','rustc',['--edition=2024','-C','overflow-checks=on',driver,'-o',native]);
const check=join(bin,'scalar-unit-check');
for (const [key,cmd,argv] of [
  ['native',native,[]],['llbc-core',check,['--trap-kind','llbc',llbc,plain]],
  ['aeneas-core',check,['--trap-kind',mode,'aeneas',doc,spec]],
]) {
  const lines=inputs.map(([x,y])=>(key==='native'?'':'0 ')+x+' '+y);
  const reply=f.run(key,cmd,argv,lines.join('\n')+'\n');
  assert.deepEqual(reply.trim().split('\n'),inputs.map(([x,y])=>{
    const value=expected(x,y);
    return key==='native'&&typeof value==='string'?'panic':String(value);
  }),key);
}
const contracts=new Contracts(out), hashes={unit:hash(doc),certificate:hash(cert)};
let baseline;
for (const name of ['legacy','owned','llbc','ordinary','compact']) {
  const js=file(name+'.mjs');
  if (name==='legacy'||name==='owned') {
    const config={owned_collections:name==='owned',export_only:['mod_signed']};
    f.run('emit-'+name,join(bin,'llbc-emit-js'),[llbc,js,save(file(name+'-bindings.json'),config)]);
  } else if (name==='llbc') f.run('emit-llbc',emit,['llbc',llbc,plain,js]);
  else {
    const repeat=file(name+'-repeat.mjs');
    for (const path of [js,repeat]) {
      absent(pair(path));
      f.run('emit-'+path.split('/').at(-1),name==='compact'?compact:emit,['aeneas',doc,spec,path,mode]);
    }
    matchPair(js,repeat);
  }
  const surface=await contracts.surface(js,['mod_signed']);
  if (baseline) contracts.compare(baseline,surface,{mod_signed:'mod_signed'});
  else baseline=surface;
  const {mod_signed}=await moduleAt(js);
  assert.deepEqual(checkRemainder(mod_signed),{cases:196,panics:15,invalid:26});
  hashes[name]=pair(js).map(hash);
}
contracts.check();
f.receipt.hashes=hashes;
f.receipt.complete=true;
f.save();
console.log('Signed remainder passed both source equations, Rust, LLBC, guarded Aeneas, and both original selections.');
