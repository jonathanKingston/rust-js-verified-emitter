import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {bindBorrowedText} from './aeneas_borrowed_text_externals.mjs';
import {bindWrappingNeg} from './aeneas_wrapping_neg_binding.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {checkOffsetClaim} from './aeneas_offset_claim.mjs';
import {companions} from './aeneas_companion_cases.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';

assert.equal(process.argv.length, 7);
const [stage,bundle,bin,base,runtime] = process.argv.slice(2).map(p => resolve(p));
const inventory = read(join(root,'tools/cli_equivalence/inventory/modules.jsonl')).trim().split('\n').map(JSON.parse);
for (const {family, name, directory, names, check, expected} of companions) {
  const out = join(base, directory), file = p => join(out, p);
  mkdirSync(out);
  const rows = inventory.filter(row => row.name === 'with_' + family + '_' + name);
  assert.equal(rows.length, 1);
  const source = save(file('source.rs'), rows[0].rust);
  const f = functionalFixture({root, stage, bundle, out, lean:'lean', integrated:true});
  f.receipt.extraction = f.extract('Companion', 'CompanionSource', source);
  const roots = names.map(n => 'CompanionSource.' + n);
  const text = family === 'text', vector = family === 'words';
  const flag = text ? '--text-values' : vector ? '--fresh-vectors' : '--word-bits';
  const modes = text ? ['--borrowed-text'] : vector ? ['--vector-append'] : [flag];
  const error = text ? 'expected closed text operations or shared string choices' :
    vector ? 'fresh vector result required' : 'expected direct bitwise operations on i32 or u32 parameters';
  let module = 'Companion';
  if (name === 'neg' || text) {
    const raw = read(file('Companion.lean'));
    const linked = text ? bindBorrowedText(raw) : bindWrappingNeg(raw,load(file('Companion.llbc')));
    assert.notEqual(linked,raw);
    assert.doesNotMatch(linked,/^axiom /m);
    module = 'Linked';
    const path = save(file('Linked.lean'),linked);
    f.run('linked','lean',[...f.kernel,'-o',file('Linked.olean'),path]);
  }
  if (flag === '--word-bits') {
    const refused = f.invoke('offset-only','lean',f.exportArgs(module, [roots[1]], 'offset-only', modes));
    f.refused(refused, error, 'uncaught exception: ', file('offset-only'), ['.json','.lean']);
  }
  f.run('export','lean',f.exportArgs(module,roots,'unit',modes));
  const doc = file('unit.json'), unit = load(doc);
  assert.deepEqual(unit.functions.map(fn => fn.name), roots);
  assert.deepEqual(unit.functions[1], {name:roots[1], parameters:['u32'], result:'u32',
    body:['add',['param',0],['literal',1]]});
  checkOffsetClaim(f, file, names, 'scalar companions ' + name, x => x);
  const select = list => ({roots:list, boundary:text ? 'checked_rust_text' : 'checked_rust_scalars',
    exports:list.map((root, i) => ({name:root.split('.')[1], function:i}))});
  const manifest = save(file('selection.json'), select(roots));
  const emit = join(bin, 'scalar-unit-emit');
  for (const label of ['aeneas','repeat']) {
    const js = file(label + '.mjs');
    absent(pair(js));
    f.run(label, emit, ['aeneas', doc, manifest, js, flag]);
  }
  matchPair(file('aeneas.mjs'), file('repeat.mjs'));
  const malformed = [
    ['width', fn => fn.body[2][1] = 2**32],
    ['operand', fn => fn.body[1][1] = 1],
    ['wrong-result', fn => fn.result = 'bool'],
    ['call', fn => fn.body[2] = ['call',roots[0],[]]],
  ];
  // The text path validates the whole Core program first. Use a well-typed
  // identity to isolate its rejection of an unrelated scalar companion.
  const invalid = text ? [['identity', fn => fn.body = ['ret',['param',0]]]] : malformed;
  invalid.push(['only', (_, functions) => functions.shift()]);
  for (const [label, change] of invalid) {
    const bad = load(doc), functions = bad.functions;
    change(functions[1], functions);
    const altered = save(file(label + '.json'), JSON.stringify(bad));
    const spec = save(file(label + '-selection.json'), select(functions.map(x => x.name)));
    const target = file(label + '.mjs');
    absent(pair(target));
    const result = f.invoke(label, emit, ['aeneas',altered,spec,target,flag]);
    refusal(result, label, 'scalar unit refused: ' + error, pair(target));
  }
  const bindings = save(file('bindings.json'), family === 'signed' ? {export_only:names} : {owned_collections:true});
  copyFileSync(runtime, file('scalar.mjs'));
  assert.equal(hash(file('scalar.mjs')), hash(runtime));
  f.run('legacy',join(bin,'llbc-emit-js'),[file('Companion.llbc'),file('legacy.mjs'),bindings]);
  copyFileSync(join(root,'tools/aeneas_companion_native.rs'),file('native.rs'));
  f.run('native-build','rustc',['--edition=2024','-Dwarnings','-C','overflow-checks=on',
    '--cfg',name,file('native.rs'),'-o',file('native')]);
  const native = f.run('rows',file('native'),[]);
  for (const key of ['legacy','aeneas'])
    assert.deepEqual(check(await moduleAt(file(key + '.mjs')), native), expected);
  f.receipt.hashes = Object.fromEntries(['source.rs','native.rs','Companion.llbc','Companion.lean',
    'unit.json','unit.lean','selection.json','bindings.json','aeneas.mjs','aeneas.d.mts',
    'legacy.mjs','legacy.d.mts','scalar.mjs','rows.stdout',...(module === 'Linked' ? ['Linked.lean'] : [])].map(p => [p,hash(file(p))]));
  f.receipt.result = expected;
  f.receipt.complete = true;
  f.save();
  console.log(directory, expected);
}
