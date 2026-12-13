import assert from 'node:assert/strict';
import {readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireKernelFalseClaim} from './lean_rejection.mjs';
import {observe} from './cli_equivalence/push_observer.mjs';
import {checkFreshText} from './aeneas_fresh_vector_checks.mjs';

export async function checkTextSequence({root, out, kernel, lean, emitter, checker,
    run, invoke, refused, exportArgs, extract, sha}) {
  const source = join(root, 'tools/cli_equivalence/text_sequence.rs');
  const fixture = extract('Sequence', 'Words', source, true);
  const file = name => join(out, name);
  const names = ['pair','repeat','reordered'], arities = [2,1,3];
  const roots = names.map(name => 'Words.' + name);
  const doc = file('words.json'), cert = file('words.lean');
  const spec = file('words-manifest.json');
  run('words-export', lean, exportArgs('Sequence.Funs', roots, 'words', ['--borrowed-text', '--vector-append']));
  const original = readFileSync(doc, 'utf8'), proof = readFileSync(cert, 'utf8');
  const check = (label, source, mode) => {
    const result = invoke(label, lean, [...kernel, cert]);
    requireClosedCompletion(result, source, label, names.length, mode);
    for (const [, axioms] of result.stdout.matchAll(/depends on axioms: \[([^\]]*)\]/g))
      assert(axioms.split(',').every(x => ['propext','Classical.choice','Quot.sound'].includes(x.trim())), axioms);
  };
  check('words-source-and-bytes', proof);
  const forged = mutateProgramCertificate(proof, 0, '(.param 1)', '(.param 0)', '["param",1]', '["param",0]');
  const wrong = JSON.parse(original);
  const copy = wrong.functions[0].body[3][3][2];
  assert.deepEqual(copy, ['string_from_str',['param',1]]);
  copy[1][1] = 0;
  try {
    writeFileSync(doc, JSON.stringify(wrong));
    requireKernelFalseClaim(invoke('words-stale', lean, [...kernel, cert]), 'stale text bytes');
    const reduced = withoutSourceProofs(forged);
    writeFileSync(cert, reduced);
    check('words-coherent-bytes', reduced, 'callee-only');
    writeFileSync(cert, forged);
    const failure = requireKernelFalseClaim(invoke('words-forged', lean, [...kernel, cert]), 'wrong text source');
    assert.match(failure, /^'AeneasCallsArtifact\.json_matches' depends on axioms:/m);
  } finally {
    writeFileSync(doc, original);
    writeFileSync(cert, proof);
  }
  check('words-restored', proof);
  writeFileSync(spec, JSON.stringify({roots, exports:names.map((name,i) => ({name,function:i})),
    boundary:'checked_rust_text'}));
  const flag = '--fresh-vectors';
  const cases = [
    ['foreign-param', '/2/1/1', 9],
    ['early-read', '/3/2/3/1', 2],
    ['reused-empty', '/3/3/3/2', ['vector_empty','string']],
    ['wrong-receiver', '/3/3/3/2/1', 0],
    ['wrong-item', '/3/3/3/3/1', 1],
    ['unregistered-copy', '/2/0', 'str_trim'],
    ['words-hidden-call', '/2/1', ['call',roots[1],[]]],
    ['wrong-element', '/3/2/1', 'bool'],
  ];
  for (const [key, path, replacement] of cases) {
    const sample = JSON.parse(original);
    const indexes = path.slice(1).split('/').map(Number);
    const last = indexes.pop();
    const node = indexes.reduce((v,i) => v[i], sample.functions[0].body);
    assert.notDeepEqual(node[last], replacement);
    node[last] = replacement;
    const input = file(key+'.json');
    writeFileSync(input, JSON.stringify(sample));
    refused(invoke(key, emitter, ['aeneas',input,spec,file(key+'.mjs'),flag]),
      'expected a fresh sequence of borrowed string copies','scalar unit refused: ',key,['.mjs','.d.mts']);
  }
  const js = file('words.mjs');
  for (const key of ['words','words-again'])
    run(key+'-oxc', emitter, ['aeneas',doc,spec,file(key+'.mjs'),flag]);
  for (const ext of ['.mjs','.d.mts']) assert.equal(sha(file('words'+ext)),sha(file('words-again'+ext)));
  const api = await import(pathToFileURL(js));
  checkFreshText(api);
  const native = file('words-native');
  run('words-native-build','rustc',['--edition=2024','-C','overflow-checks=on','--cfg','native_oracle',source,'-o',native],undefined,root);
  const decode = bytes => new TextDecoder('utf-8',{fatal:true}).decode(Uint8Array.from(bytes));
  const rows = run('words-reference',native,[]).trim().split('\n').map(line=>JSON.parse(line).map(items=>items.map(decode)));
  assert.equal(rows.length,6);
  const requests = [], expected = [];
  for (const row of rows) for (const [i,name] of names.entries()) {
    const args = row[0].slice(0,arities[i]);
    requests.push([i,...args.map(x=>'str:'+Buffer.from(x).toString('hex'))].join(' '));
    expected.push(row[i+1]);
    assert.deepEqual(api[name](...args), row[i+1]);
  }
  const result = run('words-core',checker,[flag,'aeneas',doc,spec],requests.join('\n')+'\n');
  assert.deepEqual(result.trim().split('\n').map(JSON.parse), expected);
  let histories = 0, cuts = 0;
  for (const [i,name] of names.entries()) {
    const args = rows[2][0].slice(0,arities[i]), value = rows[2][i+1];
    for (const mode of ['normal','skip','replace','reenter']) {
      observe(api[name],args,value,mode);
      histories++;
    }
    for (let cut=0;cut<2*value.length;cut++) {
      observe(api[name],args,value,'replace',cut);
      cuts++;
    }
  }
  const ts = file('words-consumer.mts');
  writeFileSync(ts, [
    'import {pair, repeat, reordered} from "./words.mjs";',
    'const words: string[] = [...pair("a", "b"), ...repeat(""), ...reordered("a", "b", "c")];',
    '// @ts-expect-error typed formals',
    'pair("a", 2);',
    '// @ts-expect-error typed result',
    'const invalid: boolean[] = repeat("a");',
  ].join('\n'));
  run('words-typescript',process.execPath,[join(root,'node_modules/typescript/bin/tsc'),
    '--strict','--noEmit','--target','es2022','--module','nodenext',ts]);
  return {fixture,nativeCoreOxcRows:expected.length,histories,cuts,refusals:cases.length,
    document:sha(doc),certificate:sha(cert),javascript:sha(js),declarations:sha(file('words.d.mts'))};
}

// Re-read both probes after the second one ran. Immediate refusal checks
// alone cannot detect a later overwrite of the input or diagnostic.
export function hiddenCallReceipts(out, sha) {
  const read = name => readFileSync(join(out,name),'utf8');
  const {commands} = JSON.parse(read('report.json'));
  const probes = commands.filter(c => ['words-hidden-call','hidden-call'].includes(c.label));
  assert.deepEqual(probes.map(c => c.label), ['words-hidden-call','hidden-call']);
  return probes.map(({label,argv,status,signal}) => {
    const words = label === 'words-hidden-call';
    const manifest = words ? 'words-manifest.json' : 'manifest.json';
    const input = join(out,label+'.json');
    assert.deepEqual(argv,['aeneas',input,join(out,manifest),join(out,label+'.mjs'),'--fresh-vectors']);
    assert.equal(status,1);
    assert.equal(signal,null);
    const body = JSON.parse(read(label+'.json')).functions[0].body;
    assert.deepEqual(words ? body[2][1] : body[3][3],['call',JSON.parse(read(manifest)).roots[1],[]]);
    const diagnostic = words ? 'expected a fresh sequence of borrowed string copies'
      : 'fresh vector item must be a scalar parameter or flat record of parameters';
    assert.equal(read(label+'.stdout'),'');
    assert.equal(read(label+'.stderr'),'scalar unit refused: '+diagnostic+'\n');
    return {label,input:sha(input),diagnostic};
  });
}
