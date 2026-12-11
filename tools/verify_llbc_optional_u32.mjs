import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';

const [emitter, check, llbc, native, stage, tsc] = process.argv.slice(2);
assert(tsc, 'expected OXC CORE-CHECK INPUT.llbc NATIVE STAGE TSC');
const directory = mkdtempSync(join(stage, 'optional-u32-'));
const roots = ['owned_editing', 'owned_zero', 'owned_max', 'owned_some'];
function manifest(label, names) {
  const path = join(directory, label + '.json');
  writeFileSync(path, JSON.stringify({
    roots: names, exports: names.map((name, index) => ({ name, function: index })),
    boundary: 'checked_rust_scalars',
  }));
  return path;
}
const unit = manifest('unit', roots);
const output = join(directory, 'unit.mjs');
const compile = (input, bindings, path) =>
  spawnSync(emitter, ['llbc', input, bindings, path], { encoding: 'utf8' });
const translation = compile(llbc, unit, output);
requireProcessSuccess(translation, 'Option<u32> owned field');
assert.equal(translation.stdout, '');
assert.equal(translation.stderr, '');
const module = await import(pathToFileURL(output));
const maximum = 4294967295;
const input = ['none', 'zero', 'max', '0', '13', String(maximum)].join('\n') + '\n';
const host = spawnSync(native, [], { encoding: 'utf8', input });
requireProcessSuccess(host, 'native Option<u32>');
assert.equal(host.stderr, '');
const reference = spawnSync(check, ['llbc', llbc, unit], {
  encoding: 'utf8', input: `0\n1\n2\n3 0\n3 13\n3 ${maximum}\n`,
});
requireProcessSuccess(reference, 'Core Option<u32>');
assert.equal(reference.stderr, '');
assert.equal(reference.stdout, host.stdout);
const values = [null, {value: 0}, {value: maximum}, {value: 0}, {value: 13}, {value: maximum}];
const expected = values.map(editing => ({ editing }));
assert.deepEqual(host.stdout.trim().split('\n').map(line => JSON.parse(line)), expected);
assert.deepEqual([
  module.owned_editing(), module.owned_zero(), module.owned_max(),
  module.owned_some(0), module.owned_some(13), module.owned_some(maximum),
], expected);
assert(Object.is(module.owned_some(-0).editing.value, -0));
assert.equal(Object.getPrototypeOf(module.owned_zero().editing), Object.prototype);
assert.notEqual(module.owned_zero().editing, module.owned_zero().editing);
assert.throws(() => module.owned_some(0n), {name: 'RangeError', message: 'Expected a Rust u32'});

const expectedDeclaration = [
  'type $Record0 = { "editing": null | { value: number } };',
  'export function owned_editing(): $Record0;',
  'export function owned_zero(): $Record0;',
  'export function owned_max(): $Record0;',
  'export function owned_some(p0: number): $Record0;',
  '',
].join('\n');
assert.equal(readFileSync(join(directory, 'unit.d.mts'), 'utf8'), expectedDeclaration);
const consumer = join(directory, 'consumer.mts');
writeFileSync(consumer, `
import { owned_editing, owned_zero, owned_max, owned_some } from './unit.mjs';
type Editing = { editing: null | { value: number } };
const none: Editing = owned_editing();
const zero: Editing = owned_zero();
const max: Editing = owned_max();
const supplied: Editing = owned_some(42);
const value: number | undefined = supplied.editing?.value;
// @ts-expect-error an optional output uses null for absence
const absent: undefined = none.editing;
// @ts-expect-error the u32 call expects Number
owned_some(0n);
`);
requireProcessSuccess(spawnSync(process.execPath, [
  tsc, '--strict', '--noEmit', '--target', 'ES2022', '--module', 'NodeNext', consumer,
], { encoding: 'utf8' }), 'typecheck Option<u32> declarations');

const source = JSON.parse(readFileSync(llbc, 'utf8'));
function constructor(document, root) {
  const option = document.translated.type_decls.find(item => item?.item_meta.lang_item === 'Option');
  const selected = document.translated.fun_decls.find(item => item?.item_meta.name.at(-1)?.Ident?.[0] === root);
  const aggregates = selected.body.Structured.body.statements
    .map(statement => statement.kind.Assign?.[1]?.Aggregate)
    .filter(Boolean);
  const aggregate = aggregates.find(value => value[0]?.Adt?.[0]?.id === option.def_id);
  const owner = aggregates.find(value => value[0]?.Adt?.[1] === null);
  assert(aggregate, `${root}: missing pinned Option constructor`);
  assert(owner, `${root}: missing pinned owned record constructor`);
  return { option, aggregate, owner };
}
function refuse(label, diagnostic, input = llbc, root = 'owned_zero') {
  const bindings = manifest(label, [root]);
  const path = join(directory, label + '.mjs');
  const result = compile(input, bindings, path);
  const stderr = `scalar unit refused: ${diagnostic}\n`;
  requireLeanRejection(result, label, stderr);
  assert.equal(result.stdout, '');
  assert.equal(result.stderr, stderr);
  assert(!existsSync(path));
  assert(!existsSync(join(directory, label + '.d.mts')));
}
// Main's generic Option output admits these scalar payloads.
const bare = ['bare_output', 'bare_bool', 'bare_usize'];
const bareOutput = join(directory, 'bare.mjs');
requireProcessSuccess(compile(llbc, manifest('bare', bare), bareOutput), 'bare scalar Option outputs');
const bareModule = await import(pathToFileURL(bareOutput));
assert.deepEqual(bare.map(name => bareModule[name]()), [null, null, null]);
assert.equal(readFileSync(join(directory, 'bare.d.mts'), 'utf8'), [
  'export function bare_output(): null | { value: number };',
  'export function bare_bool(): null | { value: boolean };',
  'export function bare_usize(): null | { value: number | bigint };',
  '',
].join('\n'));

// A copied scalar Option should materialize independent public wrappers.
const copyOutput = join(directory, 'copy.mjs');
requireProcessSuccess(compile(llbc, manifest('copy', ['copied']), copyOutput), 'copied scalar Option');
const copyModule = await import(pathToFileURL(copyOutput));
const pair = copyModule.copied(maximum);
assert.deepEqual(pair, { first: { value: maximum }, second: { value: maximum } });
assert.notEqual(pair.first, pair.second);
assert.equal(readFileSync(join(directory, 'copy.d.mts'), 'utf8'), [
  'type $Record0 = { "first": null | { value: number }; "second": null | { value: number } };',
  'export function copied(p0: number): $Record0;',
  '',
].join('\n'));

const boundary = [
  ['bare_input', 'UnsupportedSignature'],
  ['unsupported_ref', 'record/scalar frontend refuses reference or unsupported type'],
];
for (const [root, diagnostic] of boundary) {
  refuse(root, diagnostic, llbc, root);
}
const mutations = [
  ['some-no-payload', 'Option constructor variant or arity mismatch', ({aggregate}) => {
    aggregate[1].length = 0;
  }],
  ['none-with-payload', 'Option constructor variant or arity mismatch', ({aggregate}) => {
    aggregate[0].Adt[1] = 0;
  }],
  ['invalid-tag', 'Option constructor variant or arity mismatch', ({aggregate}) => {
    aggregate[0].Adt[1] = 19;
  }],
  ['invalid-option-identity', 'invalid standard Option declaration', ({option}) => {
    option.item_meta.diagnostic_item = null;
  }],
  ['unexpected-generic', 'invalid standard Option arguments', ({aggregate}) => {
    aggregate[0].Adt[0].generics.const_generics.push({});
  }],
  ['wrong-payload-type', 'Option constructor payload type mismatch', ({aggregate}) => {
    const constant = aggregate[1][0].Const.Untagged;
    assert.deepEqual(constant.ty.Untagged.Scalar.Integer, { Unsigned: 'U32' });
    constant.ty.Untagged.Scalar.Integer.Unsigned = 'U8';
    constant.kind.Integer.Unsigned[0] = 'U8';
  }],

];
for (const [label, reason, mutate] of mutations) {
  const document = structuredClone(source);
  mutate(constructor(document, 'owned_zero'));
  const input = join(directory, label + '.llbc');
  writeFileSync(input, JSON.stringify(document));
  refuse(label, reason, input);
}
console.log(`LLBC Option<u32>: ${expected.length} native/Core/Oxc comparisons, TypeScript, and ${boundary.length + mutations.length} exact refusals`);
