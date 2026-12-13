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
import {checkLiveProducts} from './aeneas_live_product_checks.mjs';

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
success(lean(['--run', 'proof/RunAeneasScalar.lean', 'Live', roots.join(','), doc, cert,
  'unit.json', '--closed-calls']), 'product exporter');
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
const rows = success(run(native, []), 'product native rows').trim().split('\n');
assert.equal(rows.length, 16);
for (const row of rows) {
  const [name, a, b, out] = row.split(' ');
  const arg = name === 'both' ? {a: JSON.parse(a), b: JSON.parse(b)} : {enabled: JSON.parse(a), count: JSON.parse(b)};
  for (const api of [reference, aeneas]) assert.equal(api[name](Object.freeze(arg)), JSON.parse(out));
}
const observations = checkLiveProducts(reference, aeneas);
assert.deepEqual(observations, {histories: 4, cuts: 26, invalid: 14});
const types = save(file('check.mts'), `import * as before from './legacy.mjs';
import * as after from './live.mjs';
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
console.log('Aeneas live products passed both source/callee and document proofs, two forgeries, 16 native results, 4 getter histories, 26 throws, 14 guard cases and repeat JS/declarations.');
