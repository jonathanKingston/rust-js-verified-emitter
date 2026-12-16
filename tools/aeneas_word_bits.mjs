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
import * as words from './aeneas_word_bits_cases.mjs';

const wrapping = process.argv[6] === '--wrapping';
assert.equal(process.argv.length, wrapping ? 7 : 6);
const [stage, bundle, bin, out] = process.argv.slice(2, 6).map(v => resolve(v));
const {check, names, samples} = wrapping ? words.wrapping : words;
const source = wrapping ? 'wrapping_checked' : 'bit_ops';
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const roots = names.map(name => 'BitSource.' + name);
f.receipt.extraction = f.extract('WordBits', 'BitSource', join(root, 'tools/' + source + '.rs'));
const flag = '--word-bits';
const doc = file('unit.json'), cert = file('unit.lean');
f.run('export', 'lean', f.exportArgs('WordBits', roots, 'unit', [flag]));
const proof = read(cert);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
requireClosedCompletion(kernel('positive', cert), proof, 'word operations', names.length);
assert.deepEqual(load(doc).functions.map(fn => fn.name), roots);

// Prove the modified document in isolation before checking the original
// declaration. Both coherent forgeries and stale documents must fail.
function changeOperation(name, root, from, to, termFrom, termTo, checked) {
  const index = names.indexOf(root);
  assert(index >= 0);
  const dir = file('wrong-' + name);
  mkdirSync(dir);
  const unit = load(doc);
  const body = unit.functions[index].body;
  const node = checked ? body : body[1];
  assert.deepEqual(node, [from, ['param', 0], ['param', 1]]);
  node[0] = to;
  save(join(dir, 'unit.json'), JSON.stringify(unit));
  const forged = mutateProgramCertificate(proof, index, termFrom, termTo,
    JSON.stringify(from), JSON.stringify(to));
  const bytes = withoutSourceProofs(forged);
  requireClosedCompletion(kernel(name + '-coherent', save(join(dir, 'Coherent.lean'), bytes)),
    bytes, 'coherent ' + name + ' mutation', names.length, 'callee-only');
  for (const [label, text, claim] of [
    [name + 'Forgery', forged, 'source_eq' + index], [name + 'Stale', proof, 'json_matches'],
  ]) {
    const path = save(join(dir, label + '.lean'), text);
    falseClaim(kernel(label, path), label, path, claim);
  }
}

if (wrapping) {
  changeOperation('Wrap', 'wrapping_add_i32', 'wrapping_add', 'wrapping_sub',
    '.wrap .add', '.wrap .sub', false);
  changeOperation('WrapShift', 'wrapping_shr_i32', 'wrapping_shr', 'wrapping_shl',
    '.wrap .shr', '.wrap .shl', false);
  // The pinned extraction supplies axioms for negation. They have no
  // unfolding equations and cannot grant authority to this profile.
  // checked_neg encounters Option<i32> before dependency resolution.
  for (const [name, declaration, reason] of [
    ['wrapping_neg_u32', 'U32.wrapping_neg', 'source has no unfolding theorem'],
    ['wrapping_neg_i32', 'I32.wrapping_neg', 'source has no unfolding theorem'],
    ['checked_neg_i32', 'I32.checked_neg', 'unsupported option payload type'],
  ]) {
    assert(read(file('WordBits.lean')).includes('axiom core.num.' + declaration + ' : '));
    const r = f.invoke(name, 'lean', f.exportArgs('WordBits', ['BitSource.' + name], name, [flag]));
    f.refused(r, reason, 'uncaught exception: ', file(name), ['.json', '.lean']);
  }
} else {
  changeOperation('Bits', 'and_u32', 'bit_and', 'bit_or', '.word .and', '.word .or', false);
  changeOperation('SignedBits', 'xor_i32', 'bit_xor', 'bit_or', '.word .xor', '.word .or', false);
  changeOperation('Shift', 'shl_u32', 'shift_left', 'shift_right', '.shift .shl', '.shift .shr', true);

  changeOperation('Divide', 'div_u32', 'div', 'rem', '.arithmetic .div', '.arithmetic .rem', true);

  // Neither an instance with different semantics nor a different argument
  // schedule is authority for this direct-parameter profile.
  const controls = save(file('Controls.lean'), `import WordBits
open Aeneas.Std
abbrev wrong : HAnd U32 U32 U32 where hAnd a _ := a
def substituted (a b : U32) : Result U32 :=
  .ok (@HAnd.hAnd U32 U32 (UScalar .U32) wrong a b)
def reversed (a b : U32) : Result U32 := .ok (b &&& a)
abbrev wrongShift : HShiftLeft U32 U32 (Result U32) where hShiftLeft a _ := .ok a
def substitutedShift (a b : U32) : Result U32 :=
  @HShiftLeft.hShiftLeft U32 U32 (Result (UScalar .U32)) wrongShift a b
def reversedShift (a b : U32) : Result U32 := b <<< a
abbrev wrongDivide : HDiv U32 U32 (Result U32) where hDiv a _ := .ok a
def substitutedDivide (a b : U32) : Result U32 :=
  @HDiv.hDiv U32 U32 (Result (UScalar .U32)) wrongDivide a b
def reversedDivide (a b : U32) : Result U32 := b / a
def stale (a b : U32) : Result U32 := do
  let i ← a / b
  let _ ← a % b
  .ok (i ||| i)
`);
  f.run('controls', 'lean', [...f.kernel, '-o', file('Controls.olean'), controls]);
  for (const [name, reason] of [
    ['substituted', 'expected an Aeneas bitwise instance'],
    ['substitutedShift', 'expected an Aeneas checked shift instance'],
    ['substitutedDivide', 'expected an Aeneas checked u32 arithmetic instance'],
    ['reversedDivide', 'expected direct bitwise operations on i32 or u32 parameters'],
    ['stale', 'expected direct bitwise operations on i32 or u32 parameters'],
    ['reversedShift', 'expected direct bitwise operations on i32 or u32 parameters'],
    ['reversed', 'expected direct bitwise operations on i32 or u32 parameters'],
  ]) {
    const r = f.invoke(name, 'lean', f.exportArgs('Controls', [name], name, [flag]));
    f.refused(r, reason, 'uncaught exception: ', file(name), ['.json', '.lean']);
  }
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
const shiftIndex = names.indexOf(wrapping ? 'wrapping_shl_i32' : 'shl_u32');
assert(shiftIndex >= 0);
const badShifts = wrapping ? [
  ['signed-count', fn => { fn.parameters[1] = 'i32'; }, shiftIndex],
  ['wrap-total', fn => { fn.body = fn.body[1]; }, shiftIndex],
  ['wrap-checked', fn => { fn.body[1][0] = 'shift_left'; }, shiftIndex],
  ['wrap-neg', fn => { fn.body[1][0] = 'wrapping_neg'; }],
] : [
  ['divide-reversed', fn => { fn.body = ['div', ['param', 1], ['param', 0]]; }, names.indexOf('div_u32')],
  ['mul-total', fn => { fn.body = ['ret', fn.body]; }, names.indexOf('mul_u32')],
  ['mask-width', fn => { fn.body[1][2][1] = 4294967296; }, names.indexOf('low_byte')],
  ['count-width', fn => { fn.body[2][2] = ['signed_literal', 2147483648]; }, names.indexOf('pack')],
  ['local-order', fn => { fn.body[3][3][1][2] = ['local', 0]; }, names.indexOf('pack')],
  ['compare-local', fn => { fn.body[3][1][1] = ['param', 0]; }, names.indexOf('even')],
  ['shift-width', fn => { fn.parameters[1] = 'u8'; }, shiftIndex],
  ['shift-result', fn => { fn.result = 'i32'; }, shiftIndex],
  ['shift-order', fn => { fn.body = ['shift_left', ['param', 1], ['param', 0]]; }, shiftIndex],
  ['shift-total', fn => { fn.body = ['ret', fn.body]; }, shiftIndex],
];
for (const [name, edit, index = 0] of [
  ['width', fn => { fn.parameters[1] = 'i32'; }],
  ['return', fn => { fn.result = 'i32'; }],
  ['op', fn => { fn.body[1][0] = 'shift'; }],
  ['operand', fn => { fn.body[1][2] = ['param', 0]; }],
  ['arity', fn => { fn.body[1].pop(); }],
  ...badShifts,
  ['ordinary', null],
]) {
  assert(index >= 0 && index < names.length);
  const unit = load(doc), failed = file(name + '.mjs');
  if (edit) edit(unit.functions[index]);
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
  join(root, 'tools/' + source + '_native.rs'), '-o', native]);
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
