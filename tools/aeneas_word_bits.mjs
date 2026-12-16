// The exact closed source and byte claims cover the same module exercised by
// the runtime comparison. Negative controls must finish with their own errors.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {requireLeanRejection} from './lean_rejection.mjs';
import {absent, Contracts, hash, load, matchPair, moduleAt, pair, read, root, save} from './cli_parity/checks.mjs';
import {check, names, samples} from './aeneas_word_bits_cases.mjs';

assert.equal(process.argv.length, 6);
const [stage, bundle, bin, out] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const roots = names.map(name => 'BitSource.' + name);
f.receipt.extraction = f.extract('WordBits', 'BitSource', join(root, 'tools/bit_ops.rs'));
const flag = '--word-bits';
const doc = file('unit.json'), cert = file('unit.lean');
f.run('export', 'lean', f.exportArgs('WordBits', roots, 'unit', [flag]));
const proof = read(cert);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
requireClosedCompletion(kernel('positive', cert), proof, 'word operations', names.length);
assert.deepEqual(load(doc).functions.map(fn => fn.name), roots);

// First prove each altered document coherent in isolation. The genuine
// source and the stale document must then fail at their own claims.
for (const [name, op] of [['and_u32', 'and'], ['xor_i32', 'xor']]) {
  const index = names.indexOf(name);
  assert(index >= 0);
  const wrong = file('wrong-' + name);
  mkdirSync(wrong);
  const changed = load(doc);
  assert.equal(changed.functions[index].body[1][0], 'bit_' + op);
  changed.functions[index].body[1][0] = 'bit_or';
  save(join(wrong, 'unit.json'), JSON.stringify(changed));
  const forged = mutateProgramCertificate(proof, index,
    '.word .' + op, '.word .or', JSON.stringify('bit_' + op), '"bit_or"');
  const onlyBytes = withoutSourceProofs(forged);
  requireClosedCompletion(kernel(name + '-coherent', save(join(wrong, 'Coherent.lean'), onlyBytes)),
    onlyBytes, 'coherent ' + name + ' mutation', names.length, 'callee-only');
  for (const [label, text, claim] of [
    ['Forged', forged, 'source_eq' + index], ['Stale', proof, 'json_matches'],
  ]) {
    const path = save(join(wrong, label + '.lean'), text);
    falseClaim(kernel(name + '-' + label, path), name + ' ' + label, path, claim);
  }
}

// Neither an instance with different semantics nor a different argument
// schedule is authority for this direct-parameter profile.
const controls = save(file('Controls.lean'), `import WordBits
open Aeneas.Std
abbrev wrong : HAnd U32 U32 U32 where hAnd a _ := a
def substituted (a b : U32) : Result U32 :=
  .ok (@HAnd.hAnd U32 U32 (UScalar .U32) wrong a b)
def reversed (a b : U32) : Result U32 := .ok (b &&& a)
`);
f.run('controls', 'lean', [...f.kernel, '-o', file('Controls.olean'), controls]);
for (const [name, reason] of [
  ['substituted', 'expected an Aeneas bitwise instance'],
  ['reversed', 'expected direct bitwise operations on i32 or u32 parameters'],
]) {
  const r = f.invoke(name, 'lean', f.exportArgs('Controls', [name], name, [flag]));
  f.refused(r, reason, 'uncaught exception: ', file(name), ['.json', '.lean']);
}

const selection = {roots, exports: names.map((name, i) => ({name, function: i})), boundary: 'checked_rust_scalars'};
const spec = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit');
const js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, spec, dest, flag]);
}
matchPair(js, file('repeat.mjs'));
const shape = 'expected direct bitwise operations on i32 or u32 parameters';
for (const [name, edit] of [
  ['width', fn => { fn.parameters[1] = 'i32'; }],
  ['return', fn => { fn.result = 'i32'; }],
  ['op', fn => { fn.body[1][0] = 'shift'; }],
  ['operand', fn => { fn.body[1][2] = ['param', 0]; }],
  ['arity', fn => { fn.body[1].pop(); }],
  ['ordinary', null],
]) {
  const unit = load(doc), failed = file(name + '.mjs');
  if (edit) edit(unit.functions[0]);
  absent(pair(failed));
  const r = f.invoke(name, emit, ['aeneas', save(file(name + '.json'), unit), spec, failed, ...(edit ? [flag] : [])]);
  requireLeanRejection(r, name, 'scalar unit refused: ' + (edit ? shape : 'Aeneas scalar JSON:'));
  assert.equal(r.stdout, '');
  assert.match(r.stderr, /^scalar unit refused: [^\n]+\n$/);
  absent(pair(failed));
}
// Changing the order of the public functions must fail before publication.
const swapped = load(spec);
[swapped.exports[0].function, swapped.exports[1].function] = [1, 0];
const dest = file('reordered.mjs');
absent(pair(dest));
const reordered = f.invoke('reordered', emit, ['aeneas', doc, save(file('reordered.json'), swapped), dest, flag]);
requireLeanRejection(reordered, 'reordered',
  'scalar unit refused: word bit operations require ordered roots with a checked scalar boundary');
assert.equal(reordered.stdout, '');
absent(pair(dest));
const bindings = save(file('bindings.json'), {owned_collections: true, export_only: names});
const legacy = file('legacy.mjs');
f.run('legacy', join(bin, 'llbc-emit-js'), [file('WordBits.llbc'), legacy, bindings]);
const contracts = new Contracts(out);
const map = Object.fromEntries(names.map(name => [name, name]));
contracts.compare(await contracts.surface(legacy, names), await contracts.surface(js, names), map);
contracts.check();
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root, 'tools/bit_ops_native.rs'), '-o', native]);
const results = f.run('rows', native, [], samples().map(row => row.join(' ')).join('\n') + '\n');
const observations = check(await moduleAt(js), results);
assert.deepEqual(check(await moduleAt(legacy), results), observations);
f.receipt.result = observations;
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'WordBits.llbc', 'WordBits.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas word operations', observations);
