// Local, bounded acceptance for the opt-in Aeneas borrowed-text adapter.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { requireClosedCompletion } from './aeneas_completion.mjs';
import { bindBorrowedText } from './aeneas_borrowed_text_externals.mjs';
import { requireKernelFalseClaim, requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 5, 'usage: aeneas_borrowed_text.mjs STAGE BUNDLE LEAN EMITTER CHECKER');
const [stage, bundle, lean, emitter, checker] = args.map(file => resolve(file));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-borrowed-text-'));
console.log(out);
const lake = join(bundle, 'backends/lean/.lake');
const packages = readdirSync(join(lake, 'packages')).sort()
  .map(name => join(lake, 'packages', name, '.lake/build/lib/lean')).filter(existsSync);
const env = {
  ...process.env,
  LEAN_PATH: [out, stage, join(lake, 'build/lib/lean'), ...packages, process.env.LEAN_PATH].filter(Boolean).join(':'),
};
const flags = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
const exporter = ['-DwarningAsError=true', '--run', join(root, 'proof/RunAeneasScalar.lean')];
const receipt = { complete: false, commands: [] };
const sha = file => createHash('sha256').update(readFileSync(file)).digest('hex');
const save = () => writeFileSync(join(out, 'report.json'), JSON.stringify(receipt, null, 2) + '\n');

function invoke(label, command, argv, input, cwd = out) {
  const result = spawnSync(command, argv, {
    cwd, env, input, encoding: 'utf8', timeout: 120_000, maxBuffer: 16 * 1024 * 1024,
  });
  for (const stream of ['stdout', 'stderr'])
    writeFileSync(join(out, label + '.' + stream), result[stream] ?? '');
  receipt.commands.push({ label, command, argv, status: result.status, signal: result.signal, error: result.error?.message });
  save();
  return result;
}
function run(...args) {
  const result = invoke(...args);
  requireProcessSuccess(result, args[0]);
  return result.stdout;
}

function extract(module, namespace, source, {ownedView = false} = {}) {
  const llbc = join(out, module + '.llbc');
  const directory = join(out, module);
  mkdirSync(directory);
  run(module + '-charon', join(bundle, 'charon'), [
    'rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
    '--dest-file=' + llbc, '--', '--crate-name=' + module.toLowerCase(), '--crate-type=lib',
    '--edition=2024', '-C', 'overflow-checks=on', source,
  ]);
  run(module + '-aeneas', join(bundle, 'aeneas'), [
    '-backend', 'lean', llbc, '-dest', directory, '-namespace', namespace, '-split-files',
  ]);
  const template = join(directory, 'FunsExternal_Template.lean');
  const external = join(directory, 'FunsExternal.lean');
  const unbound = readFileSync(template, 'utf8');
  assert.throws(() => bindBorrowedText(unbound.replace('Str → Result Bool', 'Str → Result U32')),
    /pinned external declaration/);
  if (ownedView) {
    assert.match(bindBorrowedText(unbound), /axiom alloc\.string\.String\.as_str/);
    assert.throws(() => bindBorrowedText(unbound.replace('String → Result Str', 'Bool → Result Str'), {ownedView}),
      /pinned external declaration/);
    assert.throws(() => bindBorrowedText(unbound.replaceAll('String}::as_str', 'String}::other'), {ownedView}),
      /pinned external Rust name/);
  }
  writeFileSync(external, bindBorrowedText(unbound, {ownedView}));
  for (const section of ['Types', 'FunsExternal', 'Funs'])
    run(module + '-' + section, lean, [...flags, '-o', join(directory, section + '.olean'), join(directory, section + '.lean')]);
  return { rust: sha(source), llbc: sha(llbc), template: sha(template), external: sha(external),
    source: sha(join(directory, 'Funs.lean')) };
}

function exportArgs(module, names, stem, optIn = true) {
  return [...exporter, module, names.join(','), join(out, stem + '.json'), join(out, stem + '.lean'),
    stem + '.json', '--closed-calls', ...(optIn ? ['--borrowed-text'] : [])];
}
function refusedExport(result, reason, stem) {
  const marker = 'uncaught exception: ';
  assert.equal(result.stderr, marker + reason + '\n');
  requireLeanRejection({ ...result, stderr: result.stderr.slice(marker.length) }, stem, reason);
  assert.equal(result.stdout, '');
  for (const suffix of ['.json', '.lean']) assert(!existsSync(join(out, stem + suffix)));
}

receipt.revision = run('commit', 'git', ['-C', root, 'rev-parse', 'HEAD']).trim();
receipt.tools = Object.fromEntries(Object.entries({
  lean, charon: join(bundle, 'charon'), aeneas: join(bundle, 'aeneas'), emitter, checker,
  exporter: join(stage, 'ExportAeneasScalar.olean'), model: join(stage, 'AeneasBorrowedText.olean'),
}).map(([name, file]) => [name, sha(file)]));
receipt.fixture = extract('Textops', 'TextOpsSource', join(root, 'tools/fixtures/aeneas-borrowed-text.rs'));
const names = ['ignore_str', 'is_empty', 'copy_text', 'trimmed', 'trimmed_empty'];
const roots = names.map(name => 'TextOpsSource.' + name);
refusedExport(invoke('legacy-Str-refusal', lean, exportArgs('Textops.Funs', [roots[0]], 'legacy', false)),
  'unsupported or erased nominal functional type: Aeneas.Std.Str', 'legacy');
run('export', lean, exportArgs('Textops.Funs', roots, 'text'));
const document = join(out, 'text.json');
const certificate = join(out, 'text.lean');
const original = readFileSync(document, 'utf8');
const checked = invoke('source-and-bytes', lean, [...flags, certificate]);
requireClosedCompletion(checked, readFileSync(certificate, 'utf8'), 'Borrowed text source and bytes', names.length);
const standardAxioms = new Set(['propext', 'Classical.choice', 'Quot.sound']);
for (const [, axioms] of checked.stdout.matchAll(/depends on axioms: \[([^\]]*)\]/g))
  assert(axioms.split(',').every(axiom => standardAxioms.has(axiom.trim())), axioms);
try {
  assert(original.includes('"str_trim"'));
  writeFileSync(document, original.replace('"str_trim"', '"string_from_str"'));
  requireKernelFalseClaim(invoke('stale-bytes', lean, [...flags, certificate]), 'stale borrowed text bytes');
} finally {
  writeFileSync(document, original);
}
const config = { roots, exports: names.map((name, i) => ({ name, function: i })), boundary: 'checked_rust_text' };
const manifest = join(out, 'manifest.json');
writeFileSync(manifest, JSON.stringify(config));
const output = join(out, 'text.mjs');
run('oxc', emitter, ['aeneas', document, manifest, output]);
const compiled = await import(pathToFileURL(output));
const declarations = join(out, 'text.d.mts');
for (const name of names)
  assert.match(readFileSync(declarations, 'utf8'), new RegExp('function ' + name + '\\(p0: string\\):'));
const defaultManifest = join(out, 'default-manifest.json');
writeFileSync(defaultManifest, JSON.stringify({ ...config, boundary: 'checked_rust_scalars' }));
const oldBoundary = invoke('old-boundary', emitter, ['aeneas', document, defaultManifest, join(out, 'refused.mjs')]);
requireLeanRejection(oldBoundary, 'old public boundary', 'scalar unit refused: UnsupportedSignature');
assert.equal(oldBoundary.stdout, '');
assert.equal(oldBoundary.stderr, 'scalar unit refused: UnsupportedSignature\n');
assert(!existsSync(join(out, 'refused.mjs')) && !existsSync(join(out, 'refused.d.mts')));

const whitespace = [9, 10, 11, 12, 13, 32, 133, 160, 5760, ...Array.from({length: 11}, (_, i) => 8192 + i),
  8232, 8233, 8239, 8287, 12288];
const rows = ['', 'a', '\0', 'é😀', '\uFEFF', '\u0085', '\u0085\uFEFF\u0085', ' \u200B\u180Ex\t',
  '\u2003e\u0301\0😀\u2029', ' interior \u0085 blank ', String.fromCodePoint(...whitespace),
  ...whitespace.map(point => String.fromCodePoint(point) + ' x ' + String.fromCodePoint(point))];
const hex = text => Buffer.from(text, 'utf8').toString('hex');
const native = join(out, 'native');
run('native-build', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_todo_text_probe_native.rs'), '-o', native], undefined, root);
const nativeRows = run('native', native, ['--text-rows'], rows.map(hex).join('\n') + '\n')
  .trimEnd().split('\n').map(line => line.split('|'));
assert.equal(nativeRows.length, rows.length);
const coreRows = run('core', checker, ['aeneas', document, manifest],
  rows.flatMap(row => names.map((_, i) => i + ' str:' + hex(row))).join('\n') + '\n')
  .trimEnd().split('\n').map(line => JSON.parse(line));
assert.equal(coreRows.length, rows.length * names.length);
for (const [i, row] of rows.entries()) {
  const [ignore, empty, owned, trimmed, trimmedEmpty] = nativeRows[i];
  const expected = [ignore === 'true', empty === 'true', Buffer.from(owned, 'hex').toString('utf8'),
    Buffer.from(trimmed, 'hex').toString('utf8'), trimmedEmpty === 'true'];
  assert.deepEqual(coreRows.slice(i * names.length, (i + 1) * names.length), expected, 'Core row ' + i);
  assert.deepEqual(names.map(name => compiled[name](row)), expected, 'Oxc row ' + i);
}
let coerced = 0;
const object = { toString() { coerced++; return 'x'; }, isWellFormed() { coerced++; return true; } };
const badJs = ['\uD800', '\uDC00', 'a\uD800b', undefined, null, false, 1, 1n, Symbol('x'), new String('x'), [], object];
for (const name of names) for (const invalid of badJs)
  assert.throws(() => compiled[name](invalid), { name: 'TypeError', message: 'Expected a Rust string slice' });
assert.equal(coerced, 0);
const malformed = ['ff', 'c080', 'eda080', 'f4908080', 'f09f'];
for (const bytes of malformed) {
  const result = invoke('invalid-utf8-' + bytes, checker, ['aeneas', document, manifest], '2 str:' + bytes + '\n');
  assert.equal(result.status, 1);
  assert.equal(result.signal, null);
  assert.equal(result.error, undefined);
  assert.equal(result.stdout, '');
  assert.match(result.stderr, /^scalar unit check: (?:invalid|incomplete) utf-8/);
}

const ownedSource = join(root, 'tools/fixtures/aeneas-owned-view-binding.rs');
receipt.ownedView = extract('Owned', 'OwnedSource', ownedSource, {ownedView: true});
const ownedNames = ['copy_via_owned_view', 'test_owned_view'];
const ownedRoots = ownedNames.map(name => 'OwnedSource.' + name);
run('owned-view-export', lean, exportArgs('Owned.Funs', ownedRoots, 'owned-view'));
const ownedDoc = join(out, 'owned-view.json');
const ownedCert = join(out, 'owned-view.lean');
const ownedOriginal = readFileSync(ownedDoc, 'utf8');
assert.match(ownedOriginal, /"string_as_str"/);
function checkOwnedCertificate() {
  const result = invoke('owned-source-and-bytes', lean, [...flags, ownedCert]);
  requireClosedCompletion(result, readFileSync(ownedCert, 'utf8'), 'Owned String view source and bytes', ownedNames.length);
  for (const [, axioms] of result.stdout.matchAll(/depends on axioms: \[([^\]]*)\]/g))
    assert(axioms.split(',').every(axiom => standardAxioms.has(axiom.trim())), axioms);
}
checkOwnedCertificate();
const ownedManifest = join(out, 'owned-manifest.json');
writeFileSync(ownedManifest, JSON.stringify({
  roots: ownedRoots,
  exports: ownedNames.map((name, i) => ({name, function: i})),
  boundary: 'checked_rust_text',
}));
try {
  writeFileSync(ownedDoc, ownedOriginal.replace('"string_as_str"', '"string_from_str"'));
  requireKernelFalseClaim(invoke('owned-forged-byte', lean, [...flags, ownedCert]), 'forged owned-view bytes');
  const declined = invoke('owned-forged-type', emitter,
    ['aeneas', ownedDoc, ownedManifest, join(out, 'owned-refused.mjs')]);
  requireLeanRejection(declined, 'owned-view wrong argument type',
    'scalar unit refused: functional borrowed text operation requires Str');
  assert(!existsSync(join(out, 'owned-refused.mjs')) && !existsSync(join(out, 'owned-refused.d.mts')));
} finally {
  writeFileSync(ownedDoc, ownedOriginal);
}
const ownedJs = join(out, 'owned-view.mjs');
run('owned-view-oxc', emitter, ['aeneas', ownedDoc, ownedManifest, ownedJs]);
const owned = await import(pathToFileURL(ownedJs));
const ownedCore = run('owned-view-core', checker, ['aeneas', ownedDoc, ownedManifest],
  rows.flatMap(row => ['0 str:' + hex(row), '1 str:' + hex(row) + ' 2 5']).join('\n') + '\n')
  .trimEnd().split('\n').map(line => JSON.parse(line));
for (const [index, row] of rows.entries()) {
  const expected = [row, row.length === 0 ? 8 : 7];
  assert.deepEqual(ownedCore.slice(2 * index, 2 * index + 2), expected);
  assert.deepEqual([owned.copy_via_owned_view(row), owned.test_owned_view(row, 2, 5)], expected);
}
assert.throws(() => owned.test_owned_view('', 0xffffffff, 9), {message: 'Rust panic'});
assert.throws(() => owned.test_owned_view('é', 0, 0), {message: 'Rust panic'});
const ownedNative = join(out, 'owned-native');
run('owned-native-build', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on', '--test', ownedSource, '-o', ownedNative], undefined, root);
assert.match(run('owned-native-suite', ownedNative, []), /3 passed; 0 failed/);
Object.assign(receipt.ownedView, {
  checkedClaims: ownedNames.length * 2 + 1,
  comparedRows: rows.length,
  document: sha(ownedDoc),
  certificate: sha(ownedCert),
  javascript: sha(ownedJs),
});

receipt.todo = extract('Todo', 'TodoCoreModel', join(root, 'src/todo.rs'));
const audit = join(out, 'TodoAddAxioms.lean');
writeFileSync(audit, 'import Todo.Funs\n#print axioms TodoCoreModel.add\n');
const ledger = run('actual-add-axioms', lean, [...flags, audit]);
const axiomLine = /^'TodoCoreModel\.add' depends on axioms: \[([^\]]+)\]$/m.exec(ledger);
assert(axiomLine && axiomLine[1].split(',').every(axiom => standardAxioms.has(axiom.trim())), ledger);
const add = invoke('actual-add', lean, exportArgs('Todo.Funs', ['TodoCoreModel.add'], 'actual-add'));
refusedExport(add, 'expected monomorphic direct functional call: Aeneas.Std.alloc.vec.Vec.push', 'actual-add');
Object.assign(receipt, {
  complete: true, nativeCoreOxcRows: names.length * rows.length, javascriptRefusals: names.length * badJs.length,
  malformedUtf8Refusals: malformed.length, checkedTextClaims: names.length * 2 + 1,
  document: sha(document), certificate: sha(certificate), javascript: sha(output), declarations: sha(declarations),
  actualAddRefusal: add.stderr.trimEnd(),
});
save();
console.log('Aeneas borrowed text controls passed');
