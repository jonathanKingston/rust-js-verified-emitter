import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { requireLeanRejection, requireProcessSuccess } from './lean_rejection.mjs';

const [emitter, check, llbc, native, stage] = process.argv.slice(2);
assert(stage, 'expected OXC-EMITTER CORE-CHECK INPUT.llbc NATIVE STAGE');
const directory = mkdtempSync(join(stage, 'optional-record-'));
const manifest = join(directory, 'unit.json');
writeFileSync(manifest, JSON.stringify({
  roots: ['read'], exports: [{ name: 'read', function: 0 }], boundary: 'checked_rust_scalars',
}));
const compile = (input, output) =>
  spawnSync(emitter, ['llbc', input, manifest, output], { encoding: 'utf8' });
const source = JSON.parse(readFileSync(llbc, 'utf8'));
const cases = [[false, 0], [false, 4294967295], [true, 0], [true, 1], [true, 4294967295]];
const tokens = cases.map(values => values.join(' '));
const host = spawnSync(native, [], { encoding: 'utf8', input: tokens.join('\n') + '\n' });
requireProcessSuccess(host, 'native Option<Count>');
const expected = host.stdout.trim().split('\n').map(Number);
assert.deepEqual(expected, [23, 23, 0, 1, 4294967295]);
const reference = spawnSync(check, ['llbc', llbc, manifest], {
  encoding: 'utf8', input: tokens.map(line => '0 ' + line).join('\n') + '\n',
});
requireProcessSuccess(reference, 'Core Option<Count>');
assert.equal(reference.stdout, host.stdout);

async function emitAndCompare(input, label) {
  const output = join(directory, label + '.mjs');
  const translation = compile(input, output);
  requireProcessSuccess(translation, label);
  assert.equal(translation.stderr, '');
  const module = await import(pathToFileURL(output));
  assert.deepEqual(cases.map(args => module.read(...args)), expected);
  assert(Object.is(module.read(true, -0), -0));
  assert.throws(() => module.read(1, 7), TypeError);
  assert.equal(readFileSync(join(directory, label + '.d.mts'), 'utf8'),
    'type $Record0 = { "stored": number };\nexport function read(p0: boolean, p1: number): number;\n');
}
await emitAndCompare(llbc, 'original');

function sourceNodes(document) {
  const name = entry => entry?.item_meta.name.at(-1)?.Ident?.[0];
  const {fun_decls: functions, type_decls: types} = document.translated;
  const option = types.find(entry => entry?.item_meta.lang_item === 'Option');
  const root = functions.find(entry => name(entry) === 'read');
  const load = functions.find(entry => name(entry) === 'load');
  const body = root.body.Structured.body.statements;
  const match = body.find(statement => statement.kind.Switch).kind.Switch;
  const some = match.branches[1].statements;
  const maker = load.body.Structured.body.statements
    .filter(statement => statement.kind.Assign)
    .map(statement => statement.kind.Assign[1].Aggregate)
    .find(value => value?.[0]?.Adt?.[0]?.id === option.def_id);
  assert(maker, 'Some constructor must be in the live suffix');
  return { option, match, some, maker };
}
function mutate(label, change) {
  const document = structuredClone(source);
  change(sourceNodes(document));
  const input = join(directory, label + '.llbc');
  writeFileSync(input, JSON.stringify(document));
  return input;
}

const reversed = mutate('reversed', ({match}) => {
  match.branches.reverse();
  for (const branch of match.data.branches) branch[1] = 1 - branch[1];
  match.data.branches.reverse();
});
await emitAndCompare(reversed, 'reversed-result');

const tagMismatch = 'optional record discriminant identity or arm mismatch';
const wrongMove = 'Some arm requires an immediate move of its nominal record payload';
const controls = [
  ['wrong-signed-width', 'optional record discriminant requires Isize', ({match}) => {
    match.data.branches[0][0].Untagged.ty.Untagged.Scalar.Integer.Signed = 'I32';
  }],
  ['duplicate-tag', tagMismatch, ({match}) => {
    match.data.branches[1][0].Untagged.kind.Discriminant[1] = 0;
  }],
  ['wrong-nominal-discriminant', tagMismatch, ({match}) => {
    match.data.branches[0][0].Untagged.kind.Discriminant[0].id = 1000000;
  }],
  ['same-arm', 'optional record switch requires distinct arms', ({match}) => {
    match.data.branches[0][1] = 1;
  }],
  ['implicit-fallback', 'optional record switch requires two explicit tags', ({match}) => {
    match.data.fallback = 0;
  }],
  ['wrong-variant-projection', wrongMove, ({some}) => {
    some[1].kind.Assign[1].Use[0].Move.kind.Projection[1].Field[0] = 0;
  }],
  ['non-moving-payload', wrongMove, ({some}) => {
    const use = some[1].kind.Assign[1].Use;
    use[0] = { Copy: [use[0].Move, null] };
  }],
  ['altered-move-mode', wrongMove, ({some}) => {
    some[1].kind.Assign[1].Use[1] = 'No';
  }],
  ['reuse-partially-moved-subject', 'uninitialized record/scalar local', ({some, match}) => {
    some.splice(2, 0, { kind: { Borrowck: { FakeRead: structuredClone(match.data.scrutinee.Discriminant) } } });
  }],
  ['construct-some-without-payload', 'optional record constructor variant or arity mismatch', ({maker}) => {
    maker[1].length = 0;
  }],
  ['forged-option-identity', 'invalid standard Option declaration', ({option}) => {
    option.item_meta.diagnostic_item = null;
  }],
  ['forged-option-discriminant', 'invalid standard Option declaration', ({option}) => {
    option.kind.Enum[1].discriminant.Signed[1] = '7';
  }],
];
for (const [label, reason, change] of controls) {
  const input = mutate(label, change);
  const output = join(directory, label + '.mjs');
  const result = compile(input, output);
  const expected = 'scalar unit refused: ' + reason;
  requireLeanRejection(result, label, expected);
  assert.equal(result.stderr.trimEnd(), expected);
  assert.equal(result.stdout, '');
  assert(!existsSync(output) && !existsSync(join(directory, label + '.d.mts')));
}
console.log(`LLBC Option<Record>: native/Core/Oxc equality, coherent arm reorder, ${controls.length} exact refusals`);
