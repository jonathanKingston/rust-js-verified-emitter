import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync, renameSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {requireLeanRejection, requireLeanSuccess} from './lean_rejection.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {signedPatterns} from './aeneas_signed_patterns.mjs';
import {check, names} from './aeneas_signed_matches_cases.mjs';

assert.equal(process.argv.length,7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const source = join(root, 'tools/select_signed.rs');
assert.equal(hash(source), '0ae7bc2ae2faef2cf4709d2c2add412a799edd4b1cba06cdd7ec1225adae39bd');
const llbc = file('Signed.llbc'), raw = file('Raw.lean'), lean = file('Signed.lean');
f.run('charon', join(bundle, 'charon'), ['rustc', '--preset=aeneas', '--sysroot=default',
  '--no-dedup-serialized-ast', '--dest-file=' + llbc, '--', '--crate-name=signed', '--crate-type=lib',
  '--edition=2024', '-C', 'overflow-checks=on', source]);
f.run('aeneas', join(bundle, 'aeneas'), ['-backend', 'lean', llbc, '-dest', out, '-namespace', 'MatchSource']);
renameSync(lean, raw);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
const error = requireLeanRejection(kernel('raw', raw), 'signed matching');
const line = read(raw).split('\n').findIndex(s => s.startsWith('def select_signed ')) + 1;
assert(line > 0);
assert.deepEqual(error.split('\n').filter(s => s.includes('error:')), [
  raw + ':' + line + ':52: error: Failed to compile pattern matching: Stuck at',
  raw + ':' + line + ':52: error: elabDoMatch: `sorryAx` is not a matcher',
]);
const input = load(llbc);
const corrected = signedPatterns(read(raw), input);
assert.deepEqual(corrected.tags, [-1, 0]);
assert.throws(() => signedPatterns(read(raw).replace('(-1)#iscalar', '(-2)#iscalar'), input), /pattern spelling/);
const over = structuredClone(input);
const sw = over.translated.fun_decls.flatMap(d => d?.body?.Structured?.body?.statements ?? [])
  .find(s => s.kind.Switch).kind.Switch;
sw.data.branches[0][0].Untagged.kind.Integer.Signed[1] = '-2147483649';
assert.throws(() => signedPatterns(read(raw), over), /i32 range/);
const duplicate = structuredClone(input);
 const sameSwitch = duplicate.translated.fun_decls.flatMap(d => d?.body?.Structured?.body?.statements ?? [])
   .find(s => s.kind.Switch).kind.Switch;
 sameSwitch.data.branches[1][0].Untagged.kind.Integer.Signed[1] = '-1';
 assert.throws(() => signedPatterns(read(raw), duplicate), /duplicate tag/);
 assert.throws(() => signedPatterns(read(raw).replace('(-1)#iscalar', '4294967295#iscalar'), input),
   /pattern spelling/);
 const equalities = save(file('SignedPatterns.lean'), 'import Aeneas\nopen Aeneas Aeneas.Std\n' +
  corrected.equations.map(e => e.proof).join('\n') + '\n');
const ledger = requireLeanSuccess(kernel('equalities', equalities), 'signed residues', "'signedPattern0'");
for (const {id} of corrected.equations) {
  const lines = ledger.split('\n').filter(l => l.startsWith("'" + id + "' "));
  assert.equal(lines.length, 1);
  const axioms = lines[0].match(/depends on axioms: \[(.*)\]$/);
  if (axioms) assert(axioms[1].split(', ').every(x => ['propext', 'Classical.choice', 'Quot.sound'].includes(x)));
  else assert.equal(lines[0], "'" + id + "' does not depend on any axioms");
}
save(lean, corrected.source);
f.run('source', 'lean', [...f.kernel, '-o', file('Signed.olean'), lean]);
f.receipt.extraction = {rust: hash(source), raw: hash(raw), llbc: hash(llbc), Signed: hash(lean)};
const roots = names.map(n => 'MatchSource.' + n);
const unflagged = f.invoke('unflagged', 'lean', f.exportArgs('Signed', roots, 'unflagged', []));
f.refused(unflagged, 'unsupported or erased nominal functional type: Aeneas.Std.I32',
  'uncaught exception: ', 'unflagged', ['.json', '.lean']);
const flag = '--word-bits';
f.run('export', 'lean', f.exportArgs('Signed', roots, 'unit', [flag]));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
requireClosedCompletion(kernel('positive', cert), proof, 'signed matches', 1);
const [fn] = load(doc).functions;
const branch = (tag, value, tail) => ['branch', ['equal', ['param', 0], ['signed_literal', tag]],
  ['ret', ['signed_literal', value]], tail];
assert.deepEqual(fn.body, branch(-1, 0, branch(0, 1, ['ret', ['param', 0]])));
const old = '["signed_literal",-1]', changed = '["signed_literal",-2]';
const forged = mutateProgramCertificate(proof, 0, '.signedLiteral (-1)', '.signedLiteral (-2)', old, changed);
const wrong = file('wrong');
mkdirSync(wrong);
save(join(wrong, 'unit.json'), read(doc).replace(old, changed));
const coherent = withoutSourceProofs(forged);
requireClosedCompletion(kernel('coherent', save(join(wrong, 'Coherent.lean'), coherent)),
  coherent, 'coherent changed tag', 1, 'callee-only');
const path = save(join(wrong, 'Forged.lean'), forged);
falseClaim(kernel('Forged', path), 'changed signed tag', path, 'source_eq0');
const stale = save(join(wrong, 'Stale.lean'), proof);
falseClaim(kernel('Stale', stale), 'stale signed tag', stale, 'json_matches');
const selection = {roots, exports: [{name: names[0], function: 0}], boundary:'checked_rust_scalars'};
const spec = save(file('selection.json'), selection);
const emit = join(bin,'scalar-unit-emit');
const plain = file('plain.mjs');
absent(pair(plain));
refusal(f.invoke('plain', emit, ['aeneas', doc, spec, plain]), 'plain',
  'scalar unit refused: Aeneas scalar JSON: data did not match any variant of untagged enum Scalar at line 1 column 82',
  pair(plain));
const js = file('aeneas.mjs');
for(const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, spec, dest, flag]);
}
matchPair(js, file('repeat.mjs'));
for(const [label,edit] of [
  ['wide', b => { b[1][2][1] = 4294967295; }],
  ['under', b => { b[1][2][1] = -2147483649; }],
  ['unsigned', b => { b[1][2] = ['literal', 0]; }],
  ['duplicate', b => { b[3][1][2][1] = -1; }],
  ['subject', b => { b[3][1][1][1] = 1; }],
  ['fallback', b => { b[3][3] = ['ret', ['signed_literal', 1]]; }],
  ['effect', b => { b[2] = ['negate', ['param', 0]]; }],
]) {
  const corrupt = load(doc), dest = file(label + '.mjs');
  edit(corrupt.functions[0].body);
  absent(pair(dest));
  const r = f.invoke(label,emit,['aeneas',save(file(label + '.json'),corrupt),spec,dest,flag]);
  refusal(r,label,'scalar unit refused: expected direct bitwise operations on i32 or u32 parameters',pair(dest));
}
const bindings = save(file('bindings.json'), {export_only:names});
const legacy = file('legacy.mjs');
copyFileSync(runtime, file('scalar.mjs'));
f.run('legacy',join(bin,'llbc-emit-js'),[llbc,legacy,bindings]);
const native = file('native');
f.run('rustc','rustc',['--edition=2024','-Dwarnings','-C','overflow-checks=on',
  join(root,'tools/aeneas_signed_matches_native.rs'),'-o',native]);
const rows = f.run('rows',native,[]);
f.receipt.result = check(await moduleAt(js),rows);
assert.deepEqual(check(await moduleAt(legacy),rows),f.receipt.result);
f.receipt.hashes = Object.fromEntries(['Raw.lean','SignedPatterns.lean','unit.json','unit.lean',
  'Signed.llbc','Signed.lean','aeneas.mjs','aeneas.d.mts','legacy.mjs','legacy.d.mts',
  'bindings.json','scalar.mjs','rows.stdout'].map(name => [name,hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas signed matches',f.receipt.result);
