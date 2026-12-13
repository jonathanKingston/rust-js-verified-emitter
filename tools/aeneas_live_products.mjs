// Independent from the ordinary owned-output record fixtures. Require a fresh
// source/callee/byte certificate before consuming this functional document.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {requireKernelFalseClaim} from './lean_rejection.mjs';
import {mutateCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
import {absent, artifacts, load, matchPair, moduleAt, pair, read, refusal, root, run, save, success} from './cli_parity/checks.mjs';
import {checkLiveProducts, checkSignedProducts} from './aeneas_live_product_checks.mjs';

const [bundle, bin, dir] = process.argv.slice(2);
mkdirSync(dir);
const file = name => join(dir, name);
const rust = {...process.env, RUSTUP_TOOLCHAIN: read(join(root, 'rust-toolchain.toml')).match(/channel = "([^"]+)"/)[1]};
for (const key of ['LD_LIBRARY_PATH', 'DYLD_LIBRARY_PATH', 'DYLD_FALLBACK_LIBRARY_PATH']) delete rust[key];
const env = {...process.env, LEAN_PATH: dir + ':' + process.env.LEAN_PATH};
const execute = (command, args, options) => spawnSync(command, args, {cwd: root, encoding: 'utf8', env: options});
const source = 'tools/aeneas_live_product_fixture.rs';
const opts = ['--edition=2024', '-C', 'overflow-checks=on'];
const llbc = file('Live.llbc'), doc = file('unit.json'), cert = file('Artifact.lean');
const names = ['both', 'value'], roots = names.map(name => 'ProductSource.' + name);
success(execute(join(bundle, 'charon'), ['rustc', '--preset=aeneas', '--sysroot=default',
  '--no-dedup-serialized-ast', '--dest-file=' + llbc, '--', '--crate-name=live_product_fixture',
  '--crate-type=lib', ...opts, source], rust), 'product Charon');
success(execute(join(bundle, 'aeneas'), ['-backend', 'lean', llbc, '-dest', dir, '-namespace', 'ProductSource'], rust), 'product Aeneas');
const lean = args => execute('lean', ['-DwarningAsError=true', ...args], env);
success(lean(['--root=' + dir, '-o', file('Live.olean'), file('Live.lean')]), 'product Lean');
const selected = ['read', 'second'];
const signedRoots = selected.map(name => 'ProductSource.' + name);
const signedDoc = file('signed.json'), signedCert = file('Signed.lean');
const denied = [
  ['read', [], 'unsupported or erased nominal functional type: Aeneas.Std.I32'],
  ['write', ['--signed-fields'], 'expected a direct signed field on a flat record'],
  ['cast', ['--signed-fields'], 'expected a direct signed field on a flat record'],
  ['sum', ['--signed-fields'], 'checked arithmetic is currently limited to u32'],
];
const requests = [
  ['Live', roots.join(','), doc, cert, 'unit.json', '--closed-calls'],
  ['Live', signedRoots.join(','), signedDoc, signedCert, 'signed.json', '--closed-calls', '--signed-fields'],
  ...denied.map(([name, flags]) => ['Live', 'ProductSource.' + name, file(name + '.json'),
    file(name + '.lean'), name + '.json', '--closed-calls', ...flags])
];
const outcomes = file('outcomes.json');
// Only the source-module load is shared. Each accepted artifact still passes
// a separate kernel check. Process failure never supplies a negative result.
success(lean(['--run', 'proof/RunAeneasScalar.lean', '--batch', 'Live', save(file('requests.json'), requests),
  outcomes]), 'product exporter');
assert.deepEqual(load(outcomes), [{exit_code:0,error:''}, {exit_code:0,error:''},
  ...denied.map(([, , error]) => ({exit_code:1, error}))]);
for (const request of requests.slice(2)) absent(request.slice(2, 4));
const proof = path => lean(['-j1', '-M4096', '-DElab.async=false', path]);
const original = read(cert), text = read(doc);
assert.deepEqual(load(doc).functions.map(f => f.name), roots);
requireClosedCompletion(proof(cert), original, 'functional products', roots.length);

// Change the projected index to another bool field, keeping the encoding
// witnesses coherent. The source claim itself must then fail.
const wrong = file('wrong');
mkdirSync(wrong);
const from = '["field",0,1,["param",0]]', to = '["field",0,0,["param",0]]';
const altered = mutateCertificate(original, '(.field 0 1 (.param 0))', '(.field 0 0 (.param 0))', from, to);
save(join(wrong, 'unit.json'), replaceUnique(text, from, to, 'functional product field'));
const bytesOnly = withoutSourceProofs(altered);
requireClosedCompletion(proof(save(join(wrong, 'Bytes.lean'), bytesOnly)), bytesOnly,
  'functional product coherent forgery', roots.length, 'callee-only');
requireKernelFalseClaim(proof(save(join(wrong, 'Source.lean'), altered)), 'wrong selected property');
requireKernelFalseClaim(proof(save(join(wrong, 'Original.lean'), original)), 'changed document bytes');
assert.equal(read(doc), text);

const unit = join(bin, 'scalar-unit-emit'), legacy = file('legacy.mjs'), result = file('live.mjs');
const bindings = save(file('bindings.json'), {owned_collections: true, export_only: names});
success(run(join(bin, 'llbc-emit-js'), [llbc, legacy, bindings]), 'legacy reference');
const spec = {roots, exports: names.map((name, i) => ({name, function: i})), boundary: 'checked_rust_scalars'};
const manifest = save(file('selection.json'), spec);
const emit = (input, selection, js, options) => run(unit, ['aeneas', input, selection, js, ...options], {PATH: ''});
const live = ['--live-products'];
for (const output of [result, file('repeat.mjs')]) {
  absent(pair(output));
  success(emit(doc, manifest, output, live), 'live Aeneas products');
}
matchPair(result, file('repeat.mjs'));
function reject(name, input, selection, options, why) {
  const js = file(name + '.mjs');
  absent(pair(js));
  refusal(emit(input, selection, js, options), name, 'scalar unit refused: ' + why, pair(js));
}
reject('ordinary', doc, manifest, [], 'UnsupportedSignature');
const unsupported = 'expected a read-only functional record decision tree';
reject('hidden', doc, save(file('hidden.json'), {...spec, exports: spec.exports.slice(0, 1)}), live, unsupported);
const identity = load(doc);
Object.assign(identity.functions[0], {result: {record: 0}, body: ['ret', ['param', 0]]});
reject('escaped', save(file('escape.json'), identity), manifest, live, unsupported);
const twoInputs = load(doc);
twoInputs.functions[0].parameters.push({record: 0});
reject('second-receiver', save(file('two.json'), twoInputs), manifest, live, unsupported);

const aeneas = await moduleAt(result), reference = await moduleAt(legacy);
assert.deepEqual(Object.keys(aeneas), names);
const native = file('native');
success(execute('rustc', [...opts, '--cfg', 'native_oracle', source, '-o', native], rust), 'product native');
const all = success(run(native, []), 'product native rows').trim().split('\n');
const signedRows = all.slice(0,14), rows = all.slice(14);
assert.equal(signedRows.length, 14);
assert.equal(rows.length, 16);
for (const row of rows) {
  const [name, a, b, out] = row.split(' ');
  const arg = name === 'both' ? {a: JSON.parse(a), b: JSON.parse(b)} : {enabled: JSON.parse(a), count: JSON.parse(b)};
  for (const api of [reference, aeneas]) assert.equal(api[name](Object.freeze(arg)), JSON.parse(out));
}
const observations = checkLiveProducts(reference, aeneas);
assert.deepEqual(observations, {histories: 4, cuts: 26, invalid: 14});

// Same-type field substitution exercises the source claim, independently
// of the document proof, using a second signed receiver layout.
const signedProof = read(signedCert), signedText = read(signedDoc);
assert.deepEqual(load(signedDoc).functions.map(f => f.name), signedRoots);
requireClosedCompletion(proof(signedCert), signedProof, 'signed projections', signedRoots.length);
const fromField = '["field",1,1,["param",0]]', toField = '["field",1,0,["param",0]]';
const swapped = mutateCertificate(signedProof, '(.field 1 1 (.param 0))',
  '(.field 1 0 (.param 0))', fromField, toField);
save(join(wrong, 'signed.json'), replaceUnique(signedText, fromField, toField, 'signed field'));
const coherent = withoutSourceProofs(swapped);
requireClosedCompletion(proof(save(join(wrong, 'SignedBytes.lean'), coherent)), coherent,
  'signed coherent forgery', signedRoots.length, 'callee-only');
requireKernelFalseClaim(proof(save(join(wrong, 'SignedSource.lean'), swapped)), 'wrong signed index');
requireKernelFalseClaim(proof(save(join(wrong, 'SignedOriginal.lean'), signedProof)), 'wrong signed bytes');
const signedSpec = save(file('signed-selection.json'), {...spec, roots:signedRoots,
  exports:selected.map((name, i) => ({name, function:i}))});
const signed = file('signed.mjs'), oldSigned = file('old-signed.mjs');
const signedBindings = save(file('signed-bindings.json'), {owned_collections:true, export_only:selected});
success(run(join(bin, 'llbc-emit-js'), [llbc, oldSigned, signedBindings]), 'signed reference');
for (const js of [signed, file('signed-repeat.mjs')]) {
  absent(pair(js));
  success(emit(signedDoc, signedSpec, js, live), 'signed products');
}
matchPair(signed, file('signed-repeat.mjs'));
const before = await moduleAt(oldSigned), after = await moduleAt(signed);
assert.deepEqual(Object.keys(after), selected);
checkSignedProducts(before, after);
for (const row of signedRows) {
  const [name, x, y, out] = row.split(' ');
  const arg = name === 'read' ? {x:Number(x), y:JSON.parse(y)} : {first:Number(x), second:Number(y)};
  for (const api of [before, after]) assert.equal(api[name](Object.freeze(arg)), Number(out));
}
reject('ordinary-signed', signedDoc, signedSpec, [], 'Aeneas scalar JSON: data did not match any variant of untagged enum Scalar at line 1 column 87');
const changed = load(signedDoc);
changed.functions[0].body = ['branch', ['field', 0, 1, ['param', 0]], changed.functions[0].body, changed.functions[0].body];
reject('signed-branch', save(file('branch.json'), changed), signedSpec, live, unsupported);
save(file('signed-report.json'), {rows:signedRows.length, legacy:artifacts(oldSigned), live:artifacts(signed)});
const types = save(file('check.mts'), `import * as before from './legacy.mjs';
import * as after from './live.mjs';
import * as oldSigned from './old-signed.mjs';
import * as signed from './signed.mjs';
const sameSigned: typeof oldSigned = signed;
const reverseSigned: typeof signed = oldSigned;
const x: number = sameSigned.read({x:-1,y:false});
// @ts-expect-error Signed fields require numbers.
reverseSigned.second({first:true,second:1});
const same: typeof before = after;
const reverse: typeof after = before;
const flag: boolean = same.both({a: true, b: false});
const n: number = reverse.value({enabled: true, count: 3});
// @ts-expect-error Both fields are required.
after.both({a: true});
// @ts-expect-error Bool is distinct from a numeric count.
after.value({enabled: true, count: false});
`);
success(run('node', [join(root, 'node_modules/typescript/bin/tsc'), '--noEmit', '--strict',
  '--module', 'NodeNext', types]), 'functional product types');
save(file('report.json'), {rows: rows.length, ...observations, legacy: artifacts(legacy), live: artifacts(result)});
console.log('Signed projection proofs, refusals, 14 native executions and live signed bounds passed.');
console.log('Aeneas live products passed both source/callee and document proofs, two forgeries, 16 native results, 4 getter histories, 26 throws, 14 guard cases and repeat JS/declarations.');
