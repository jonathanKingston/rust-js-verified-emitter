// Public unhosted text values. Use the same source as LLBC for all four
// choices. The linked operations are separate from Pattern extraction.
import assert from 'node:assert/strict';
import {mkdirSync, readFileSync, writeFileSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {requireKernelFalseClaim, requireLeanRejection} from './lean_rejection.mjs';
import {checkTextValues} from './aeneas_text_value_checks.mjs';

const args = process.argv.slice(2);
assert.equal(args.length,4,'usage: aeneas_text_values.mjs STAGE BUNDLE LEAN BIN');
const [stage,bundle,lean,bin] = args.map(a=>resolve(a));
const root = fileURLToPath(new URL('..',import.meta.url));
const out = join(root,'target/browser-fixtures/aeneas-records/text');
mkdirSync(out);
const file = name=>join(out,name);
const {kernel,receipt,sha,save,invoke,run,extract,exportArgs,refused} =
  functionalFixture({root,stage,bundle,lean,out,integrated:true});
const emitter = join(bin,'scalar-unit-emit'), checker = join(bin,'scalar-unit-check');
receipt.revision = run('revision','git',['-C',root,'rev-parse','HEAD']).trim();
receipt.tools = Object.fromEntries(Object.entries({lean,emitter,checker,
  charon:join(bundle,'charon'),aeneas:join(bundle,'aeneas'),
  model:join(stage,'AeneasBorrowedText.olean'), exporter:join(stage,'ExportAeneasScalar.olean')
}).map(([name,path])=>[name,sha(path)]));
const flag = '--text-values';
const decode = bytes=>new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(Uint8Array.from(bytes));
const names = ['choose','swap','first','repeat'];
const links = ['trimmed','trimmed_empty','see'];

function certificate(id,doc,cert) {
  const raw = readFileSync(doc,'utf8'), source = readFileSync(cert,'utf8');
  const check = (label,text,mode)=>{
    const result = invoke(id+label,lean,[...kernel,cert]);
    requireClosedCompletion(result,text,id+label,4,mode);
    for (const [,axioms] of result.stdout.matchAll(/depends on axioms: \[([^\]]*)\]/g))
      assert(axioms.split(',').every(a=>['propext','Classical.choice','Quot.sound'].includes(a.trim())),axioms);
  };
  check('-source-bytes',source);
  const forged = id==='choices'
    ? mutateProgramCertificate(source,0,'(.param 0)','(.param 1)','["param",0]','["param",1]')
    : mutateProgramCertificate(source,1,'(.local 0)','(.param 0)','["local",0]','["param",0]');
  const wrong = JSON.parse(raw);
  if (id==='choices') {
    assert.deepEqual(wrong.functions[0].body[2],['ret',['param',0]]);
    wrong.functions[0].body[2][1][1] = 1;
  } else {
    assert.deepEqual(wrong.functions[1].body[3],['str_is_empty',['local',0]]);
    wrong.functions[1].body[3][1] = ['param',0];
  }
  try {
    writeFileSync(doc,JSON.stringify(wrong));
    requireKernelFalseClaim(invoke(id+'-stale',lean,[...kernel,cert]),id+' stale bytes');
    const control = withoutSourceProofs(forged);
    writeFileSync(cert,control);
    check('-coherent',control,'callee-only');
    writeFileSync(cert,forged);
    const failure = invoke(id+'-false-source',lean,[...kernel,cert]);
    const choice = id==='choices';
    const reason = choice ? requireLeanRejection(failure,'false choice') :
      requireKernelFalseClaim(failure,'false trim');
    const index = choice ? 0 : 1;
    const lines = forged.split('\n');
    const start = lines.findIndex(line=>line.startsWith('theorem source_eq'+index+' '));
    const line = lines.findIndex((line,i)=>i>start && line.startsWith('  scalar_finish '))+1;
    assert(start>=0 && line>start && line<=lines.indexOf('#print axioms source_eq'+index));
    assert.deepEqual(reason.split('\n').filter(s=>s.includes('error:')),[
      cert+':'+line+':2: error: Tactic `apply` failed: could not unify the '+
      (choice?'type':'conclusion')+' of the term'
    ]);
    if (choice) assert(reason.includes('⊢ p2 = true → p1 = p0'));
    else assert.match(reason,/AeneasBorrowedText\.isEmpty p0[\s\S]*AeneasBorrowedText\.isEmpty x/);
    assert.match(reason,/^'AeneasCallsArtifact\.json_matches' depends on axioms:/m);
  } finally {
    writeFileSync(doc,raw);
    writeFileSync(cert,source);
  }
  check('-restored',source);
}

async function compile(choice) {
  const id = choice?'choices':'linked';
  const input = join(root,'tools',choice?'cli_equivalence/string_choice.rs':'fixtures/aeneas-text-values.rs');
  const selected = choice?names:links;
  const module = choice?'Views':'Unary';
  const ns = choice?'TextView':'UnarySource';
  const source = extract(module,ns,input,!choice);
  const roots = selected.map(name=>ns+'.'+name);
  const modes = ['--borrowed-text','--string-choices'];
  const negative = (decl,opts,reason)=>{
    const label = id+'-wrong-mode';
    refused(invoke(label,lean,exportArgs(decl,roots,label,opts)),reason,'uncaught exception: ',label,['.json','.lean']);
  };
  if (choice) negative(module,['--borrowed-text'],'public borrowed string results are outside current admission');
  else negative(module+'.Funs',modes,'expected a closed choice between borrowed text parameters');
  const doc = file(id+'.json'), cert = file(id+'.lean'), manifest = file(id+'-manifest.json');
  run(id+'-export',lean,exportArgs(choice?module:module+'.Funs',roots,id,choice?modes:['--borrowed-text']));
  certificate(id,doc,cert);
  const policy = {roots,exports:selected.map((name,i)=>({name,function:i})),boundary:'checked_rust_text'};
  writeFileSync(manifest,JSON.stringify(policy));
  const decline = (label,data,config,options,reason)=>{
    const stem=id+'-'+label, bad=file(stem+'.json'), spec=file(stem+'-manifest.json');
    writeFileSync(bad,JSON.stringify(data));
    writeFileSync(spec,JSON.stringify(config));
    refused(invoke(stem,emitter,['aeneas',bad,spec,file(stem+'.mjs'),...options]),
      reason,'scalar unit refused: ',stem,['.mjs','.d.mts']);
  };
  const good=JSON.parse(readFileSync(doc,'utf8'));
  decline('boundary',good,{...policy,boundary:'checked_rust_scalars'},[flag],
    'text values require a plain checked text boundary');
  if (choice) {
    decline('ordinary',good,policy,[],'UnsupportedSignature');
    const outOfScope = structuredClone(good);
    outOfScope.functions[0].body[2][1] = ['local',0];
    decline('wrong-scope',outOfScope,policy,[flag],'out-of-scope scalar value');
    const foreign = structuredClone(good);
    foreign.functions[0].body[2][1] = ['param',33];
    decline('foreign',foreign,policy,[flag],'unknown parameter');
    const malformed = [
      ['flag',b=>{b[1][1]=0;}],
      ['arm',b=>{b[2][1][1]=2;}],
      ['computed',b=>{b[1]=['boolean',true];}],
      ['nested',b=>{b[3]=['branch',b[1],b[2],b[3]];}],
    ];
    for (const [label,edit] of malformed) {
      const wrong=structuredClone(good);
      edit(wrong.functions[0].body);
      decline(label,wrong,policy,[flag],label==='computed'||label==='nested'
        ? 'expected closed text operations or shared string choices':'expected a closed shared string choice');
    }
  }
  const js=file(id+'.mjs');
  for (const stem of [id,id+'-repeat'])
    run(stem+'-emit',emitter,['aeneas',doc,manifest,file(stem+'.mjs'),flag]);
  for (const ext of ['.mjs','.d.mts']) assert.equal(sha(file(id+ext)),sha(file(id+'-repeat'+ext)));
  const api=await import(pathToFileURL(js));
  assert.deepEqual(Object.keys(api).sort(),[...selected].sort());
  const native=file(id+'-native');
  run(id+'-build','rustc',['--edition=2024','-C','overflow-checks=on','--cfg','native_oracle',input,'-o',native],undefined,root);
  const rows=run(id+'-rows',native,[]).trim().split('\n').map(line=>JSON.parse(line));
  assert.equal(rows.length,choice?50:13);
  const requests=[], expected=[];
  for (const row of rows) {
    const [s,encoded] = row;
    const [a,b,...values]=choice?encoded.map(decode):[decode(s),null,decode(encoded),row[2],row[3]];
    for (const [i,name] of selected.entries()) {
      const args = !choice?[a]:name==='swap'?[a,s,b]:name==='first'?[s,a,b]:[a,b,s];
      assert.equal(api[name](...args),values[i]);
      requests.push([i,...args.map(v=>typeof v==='boolean'?v:'str:'+Buffer.from(v).toString('hex'))].join(' '));
      expected.push(values[i]);
    }
  }
  const result=run(id+'-core',checker,[flag,'aeneas',doc,manifest],requests.join('\n')+'\n');
  assert.deepEqual(result.trim().split('\n').map(line=>JSON.parse(line)),expected);
  receipt[id]={source,rows:expected.length,document:sha(doc),certificate:sha(cert),js:sha(js),types:sha(file(id+'.d.mts'))};
  return api;
}
const choices = await compile(true), linked = await compile(false);
receipt.invalid = checkTextValues(choices, linked);
assert.equal(receipt.invalid,212);
const ts=file('consumer.mts');
writeFileSync(ts,[
  'import {choose, first, swap, repeat} from "./choices.mjs";',
  'import {trimmed, trimmed_empty, see} from "./linked.mjs";',
  'const ok: boolean = trimmed_empty(trimmed(choose("a","b",true))) && see(repeat("a","b",false));',
  'const text: string = first(ok,swap("",ok,""),"");',
  '// @ts-expect-error condition must be boolean',
  'choose("a","b",1);',
  '// @ts-expect-error wrong return type',
  'const bad: string = see(text);'
].join('\n'));
run('typescript',process.execPath,[join(root,'node_modules/typescript/bin/tsc'),
  '--strict','--noEmit','--target','es2022','--module','nodenext',ts]);
receipt.complete=true;
save();
console.log('Aeneas text values passed 239 native/Core/Oxc rows, 212 boundary refusals and two source and byte mutations.');
