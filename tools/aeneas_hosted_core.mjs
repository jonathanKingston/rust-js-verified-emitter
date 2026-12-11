// Replay typed interchange controls against the real checked TodoMVC host ABI.
// The small program below is a synthetic Core adapter fixture. Its bodies
// are not claimed to be an Aeneas extraction or a Lean source certificate.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {copyFileSync, existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join, resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 5, 'expected EMITTER LLBC LEAN APPROVED_BINDINGS DOM_CHECKED');
const [emitter, llbc, lean, bindings, checkedHost] = args.map(arg => resolve(arg));
const out = mkdtempSync(join(tmpdir(), 'aeneas-hosted-core-'));
const path = name => join(out, name);
const digest = data => createHash('sha256').update(data).digest('hex');
const write = (name, value) => writeFileSync(path(name), JSON.stringify(value));
const llbcSource = readFileSync(llbc, 'utf8');
const leanSource = readFileSync(lean, 'utf8');
const {translated} = JSON.parse(llbcSource);
const [target] = translated.target_information;
assert.equal(target.value.target_pointer_size, 8);
const root = 'TodoMvcModel.HostedFixture.write';
const sink = 'TodoMvcModel.dom_write_json';
const doc = {
  version: 1,
  source_target: {
    version: 1, module_name: 'TodoDomLinked', target_key: target.key,
    pointer_bytes: 8, lean_pointer_bits: 64,
    llbc_sha256: digest(llbcSource), llbc_bytes: Buffer.byteLength(llbcSource),
    lean_sha256: digest(leanSource), lean_bytes: Buffer.byteLength(leanSource),
  },
  records: [
    {name: 'TodoMvcModel.todo.Snapshot', fields: [
      {name: 'version', ty: 'u32'}, {name: 'next_id', ty: 'u32'}, {name: 'tasks', ty: {vector: {record: 1}}},
    ]},
    {name: 'TodoMvcModel.todo.SavedTask', fields: [
      {name: 'id', ty: 'u32'}, {name: 'completed', ty: 'bool'}, {name: 'title', ty: 'string'},
    ]},
  ],
  hosts: [{name: sink, symbol: 'dom_write_json', parameters: ['str', {record: 0}], result: 'unit'}],
  functions: [{
    name: root, parameters: ['str', 'u32'], result: 'unit',
    body: ['call', sink, [
      ['param', 0],
      ['record', 0, [['literal', 1], ['param', 1], ['vector_empty', {record: 1}]]],
    ]],
  }],
};
const manifest = {
  roots: [root], exports: [{name: 'save', function: 0}], boundary: 'checked_rust_text',
  source_artifacts: {module_name: 'TodoDomLinked', llbc: llbcSource, lean_module: leanSource},
};
function emit(name, document, config, imported = bindings) {
  write(name + '.json', document);
  write(name + '-manifest.json', config);
  const argv = ['aeneas', path(name + '.json'), path(name + '-manifest.json'), path(name + '.mjs')];
  if (imported) argv.push('--host-bindings', imported);
  return spawnSync(emitter, argv, {encoding: 'utf8', timeout: 20000});
}
function refuse(name, mutate, diagnostic, imported = bindings) {
  const candidate = structuredClone(doc), config = {...manifest, source_artifacts: {...manifest.source_artifacts}};
  mutate(candidate, config);
  const result = emit(name, candidate, config, imported);
  requireLeanRejection(result, name, diagnostic);
  assert.equal(result.stdout, '');
  assert(!existsSync(path(name + '.mjs')) && !existsSync(path(name + '.d.mts')));
}

requireProcessSuccess(emit('first', doc, manifest), 'authorized owned snapshot sink');
requireProcessSuccess(emit('repeat', doc, manifest), 'repeat authorized owned snapshot sink');
for (const extension of ['.mjs', '.d.mts'])
  assert.deepEqual(readFileSync(path('first' + extension)), readFileSync(path('repeat' + extension)));
assert.match(readFileSync(path('first.d.mts'), 'utf8'), /export function save\(p0: string, p1: number\): void/);

const untrusted = 'scalar unit refused: Aeneas host call requires the original authorized declaration and signature';
refuse('not-opted-in', () => {}, 'scalar unit refused: functional hosts require explicit authorization', '');
refuse('fake-symbol', candidate => { candidate.hosts[0].symbol = 'dom_read_json'; }, untrusted);
refuse('fake-callee', candidate => { candidate.hosts[0].name = 'TodoMvcModel.dom_persist_other'; }, untrusted);
refuse('fake-nominal', candidate => { candidate.records[1].name = 'TodoMvcModel.todo.Task'; }, untrusted);
refuse('fake-field', candidate => { candidate.records[1].fields[1].ty = 'u32'; }, untrusted);
refuse('bad-source-bytes', (_, config) => { config.source_artifacts.lean_module += '\n'; },
  'scalar unit refused: Aeneas source artifact byte binding mismatch');
refuse('unknown-host-call', candidate => { candidate.functions[0].body[1] = 'TodoMvcModel.other'; },
  'scalar unit refused: missing functional root/callee');
const forgedBindings = JSON.parse(readFileSync(bindings, 'utf8'));
forgedBindings.host_signatures.dom_write_json[1] = 'u32';
write('forged-bindings.json', forgedBindings);
refuse('forged-abi', () => {}, 'scalar unit refused: host schema disagrees with authorized capability: dom_write_json',
  path('forged-bindings.json'));

copyFileSync(checkedHost, path('dom-checked.mjs'));
const {save} = await import(pathToFileURL(path('first.mjs')));
const observed = [];
globalThis.localStorage = {
  setItem(key, payload) {
    observed.push([key, payload]);
    if (key === 'denied') throw new TypeError('denied storage');
  },
};
assert.equal(save('é\0🦀', 4294967295), undefined);
assert.equal(save('denied', 7), undefined);
assert.deepEqual(observed, [
  ['é\0🦀', '{"version":1,"next_id":4294967295,"tasks":[]}'],
  ['denied', '{"version":1,"next_id":7,"tasks":[]}'],
]);
assert.throws(() => save('\ud800', 1), {name: 'TypeError', message: 'Expected a Rust string slice'});
assert.throws(() => save('', 4294967296), {name: 'RangeError', message: 'Expected a Rust u32'});
assert.equal(observed.length, 2);

// The hosted fixture exercises the same byte literal and private match node
// forms emitted by the source-scoped mount, before the original checked sink.
const privateRoot = 'TodoMvcModel.HostedFixture.matchEditing';
const privateManifest = {...manifest, roots: [privateRoot], exports: [{name: 'saveEditing', function: 0}]};
const escapedKey = 'é"\\\0🦀\r\n\u2028\u2029</script>;globalThis.aeneasLiteralProbe=true;';
const privateNodes = structuredClone(doc);
privateNodes.records.push({name: 'TodoMvcModel.HostedFixture.EditState', fields: [{name: 'editing', ty: 'optional_u32'}]});
privateNodes.functions.push({
  name: privateRoot, parameters: ['bool', 'u32', 'u32'], result: 'unit',
  body: ['bind', 'optional_u32', ['branch', ['param', 0],
    ['ret', ['optional_u32_some', ['param', 1]]], ['ret', ['optional_u32_none']]],
  ['bind', {record: 2}, ['ret', ['record', 2, [['local', 0]]]],
    ['match_optional_u32', ['field', 2, 0, ['local', 1]],
      ['call', root, [['str_literal', [...Buffer.from(escapedKey)]], ['local', 2]]],
      ['call', root, [['str_literal', []], ['param', 2]]]]]],
});
requireProcessSuccess(emit('private-values', privateNodes, privateManifest), 'hosted literal and optional edit');
requireProcessSuccess(emit('private-values-repeat', privateNodes, privateManifest), 'repeat private value output');
for (const extension of ['.mjs', '.d.mts'])
  assert.deepEqual(readFileSync(path('private-values' + extension)), readFileSync(path('private-values-repeat' + extension)));
assert.match(readFileSync(path('private-values.d.mts'), 'utf8'), /saveEditing\(p0: boolean, p1: number, p2: number\): void/);
const {saveEditing} = await import(pathToFileURL(path('private-values.mjs')));
const beforeEditing = observed.length;
assert.equal(saveEditing(true, 0, 99), undefined);
assert.equal(saveEditing(true, 4294967295, 99), undefined);
assert.equal(saveEditing(false, 2, 17), undefined);
assert.deepEqual(observed.slice(beforeEditing), [
  [escapedKey, '{"version":1,"next_id":0,"tasks":[]}'],
  [escapedKey, '{"version":1,"next_id":4294967295,"tasks":[]}'],
  ['', '{"version":1,"next_id":17,"tasks":[]}'],
]);
assert.equal(globalThis.aeneasLiteralProbe, undefined);
function refusePrivate(name, mutate, diagnostic) {
  const candidate = structuredClone(privateNodes);
  mutate(candidate.functions[1]);
  const result = emit(name, candidate, privateManifest);
  requireLeanRejection(result, name, 'scalar unit refused: ' + diagnostic);
  assert.equal(result.stdout, '');
  assert(!existsSync(path(name + '.mjs')) && !existsSync(path(name + '.d.mts')));
}
for (const [name, bytes, reason] of [
  ['raw-string-literal', 'text', 'expected UTF-8 byte array for Str literal'],
  ['nonintegral-byte', [1.5], 'expected u8 byte in Str literal'],
  ['overwide-byte', [256], 'Str literal byte out of u8 range'],
  ['invalid-utf8', [0xc0, 0x80], 'functional Str literal requires valid UTF-8'],
  ['utf8-surrogate', [0xed, 0xa0, 0x80], 'functional Str literal requires valid UTF-8'],
]) refusePrivate(name, fn => { fn.body[3][3][2][2][0][1] = bytes; }, reason);
refusePrivate('wrong-edit-payload', fn => { fn.body[2][2][1][1] = ['boolean', true]; },
  'functional optional u32 payload requires u32');
refusePrivate('wrong-edit-subject', fn => { fn.body[3][3][1] = ['param', 1]; },
  'functional optional u32 match requires Option<u32>');
refusePrivate('absent-payload-escape', fn => { fn.body[3][3][3][2][1] = ['local', 2]; }, 'out-of-scope scalar value');
refusePrivate('public-edit-parameter', fn => { fn.parameters[0] = 'optional_u32'; },
  'public Aeneas Option<u32> is outside current admission');
refusePrivate('public-edit-result', fn => { fn.result = 'optional_u32'; },
  'public Aeneas Option<u32> is outside current admission');

// Non-contiguous u32 tags exercise the same nominal match node as the
// mount renderer. The zero arm continues the loop and the wide arm calls
// an otherwise unreachable private helper before returning a captured value.
const enumRoot = 'TodoMvcModel.HostedFixture.filterLoop';
const enumWriter = 'TodoMvcModel.HostedFixture.filterArmWrite';
const enumManifest = {...manifest, roots: [enumRoot], exports: [{name: 'saveFilter', function: 0}]};
const wide = 2147483649;
const max = 4294967295;
const tagLayout = [0, wide, max];
const enumDoc = structuredClone(doc);
enumDoc.enums = ['Selected', 'Foreign'].map(name => ({
  name: 'TodoMvcModel.HostedFixture.' + name, discriminants: tagLayout,
}));
const writeKey = text => ['str_literal', [...Buffer.from(text)]];
const enumTree = ['match_enum', 0, ['local', 0], [
  [max, ['done', ['literal', max]]],
  [0, ['branch', ['equal', ['local', 1], ['literal', 0]],
    ['continue', [['literal', 1]]], ['done', ['local', 1]]]],
  [wide, ['bind', 'unit', ['call', enumWriter, [writeKey('filter-arm'), ['param', 0]]], ['done', ['param', 1]]]],
]];
enumDoc.functions.push({...doc.functions[0], name: enumWriter});
enumDoc.functions.push({
  name: enumRoot, parameters: ['u32', 'u32'], result: 'unit',
  body: ['bind', {enum: 0}, ['branch', ['equal', ['param', 0], ['literal', 0]],
    ['ret', ['enum_literal', 0, 0]], ['branch', ['equal', ['param', 0], ['literal', 1]],
      ['ret', ['enum_literal', 0, wide]], ['ret', ['enum_literal', 0, max]]]],
  ['bind', 'u32', ['loop', 'u32', ['u32'], [['literal', 0]], enumTree],
    ['call', root, [writeKey('filter-result'), ['local', 1]]]]],
});
requireProcessSuccess(emit('enum-match', enumDoc, enumManifest), 'exhaustive hosted enum match');
requireProcessSuccess(emit('enum-match-repeat', enumDoc, enumManifest), 'repeat hosted enum match');
for (const extension of ['.mjs', '.d.mts'])
  assert.deepEqual(readFileSync(path('enum-match' + extension)), readFileSync(path('enum-match-repeat' + extension)));
const {saveFilter} = await import(pathToFileURL(path('enum-match.mjs')));
const beforeEnum = observed.length;
for (const input of [0, 1, 2]) assert.equal(saveFilter(input, 43), undefined);
assert.deepEqual(observed.slice(beforeEnum).map(([key, value]) => [key, JSON.parse(value).next_id]), [
  ['filter-result', 1], ['filter-arm', 1], ['filter-result', 43], ['filter-result', max],
]);
function refuseEnum(name, mutate, reason) {
  const candidate = structuredClone(enumDoc);
  mutate(candidate.functions[2].body[3][2][4]);
  const result = emit(name, candidate, enumManifest);
  requireLeanRejection(result, name, 'scalar unit refused: ' + reason);
  assert.equal(result.stdout, '');
  assert(!existsSync(path(name + '.mjs')) && !existsSync(path(name + '.d.mts')));
}
refuseEnum('duplicate-enum-arm', tree => { tree[3][1][0] = max; }, 'duplicate Aeneas enum match tag');
refuseEnum('omitted-enum-arm', tree => { tree[3].pop(); }, 'nonexhaustive Aeneas enum match');
refuseEnum('unknown-enum-arm', tree => { tree[3][1][0] = 2; }, 'unknown Aeneas enum match tag');
refuseEnum('overwide-enum-arm', tree => { tree[3][1][0] = 4294967296; }, 'Aeneas enum match tag exceeds u32');
refuseEnum('foreign-enum-subject', tree => { tree[2] = ['enum_literal', 1, 0]; }, 'Aeneas enum match nominal type mismatch');
refuseEnum('nonnominal-enum-subject', tree => { tree[2] = ['literal', 0]; }, 'Aeneas enum match nominal type mismatch');
const plainEnum = {version: 1, enums: enumDoc.enums, functions: [{
  name: enumRoot, parameters: [], result: 'unit',
  body: ['match_enum', 0, ['enum_literal', 0, 0], tagLayout.map(tag => [tag, ['ret', ['unit']]])],
}]};
const plainManifest = {roots: [enumRoot], exports: enumManifest.exports, boundary: 'checked_rust_scalars'};
const plainResult = emit('plain-enum-match', plainEnum, plainManifest, '');
requireLeanRejection(plainResult, 'plain enum match', 'scalar unit refused: unsupported Aeneas result/effect node');
assert.equal(plainResult.stdout, '');
assert(!existsSync(path('plain-enum-match.mjs')) && !existsSync(path('plain-enum-match.d.mts')));

const reader = 'TodoMvcModel.dom_read_json';
const readRoot = 'TodoMvcModel.HostedFixture.read';
const recordElement = {record: 1};
const shape = ['u32', 'u32', {vector: recordElement, item: {record: 1, fields: ['u32', 'bool', 'string']}}];
const subscript = ['cast', 'usize', ['param', 1]];
const rows = ['field', 0, 2, ['local', 1]];
const read = structuredClone(doc);
read.hosts.push({name: reader, symbol: 'dom_read_json', parameters: ['str'], result: {optional_record: 0}});
read.functions.push({
  name: readRoot, parameters: ['str', 'u32'], result: 'u32',
  body: ['bind', {optional_record: 0}, ['call', reader, [['param', 0]]],
    ['match_optional_record', 0, shape, ['local', 0],
      ['branch', ['less', subscript, ['vector_length', recordElement, rows]],
        ['bind', {record: 1}, ['vector_index', recordElement, rows, subscript], ['ret', ['field', 1, 0, ['local', 2]]]],
        ['ret', ['literal', 0]]],
      ['ret', ['literal', 0]]]],
});
const readManifest = {...manifest, roots: [root, readRoot], exports: [...manifest.exports, {name: 'read', function: 1}]};
requireProcessSuccess(emit('wire', read, readManifest), 'authorized live snapshot reader and owned writer');
requireProcessSuccess(emit('wire-repeat', read, readManifest), 'repeat live snapshot');
for (const extension of ['.mjs', '.d.mts'])
  assert.deepEqual(readFileSync(path('wire' + extension)), readFileSync(path('wire-repeat' + extension)));
function refuseWire(name, mutate, diagnostic) {
  const candidate = structuredClone(read);
  mutate(candidate);
  requireLeanRejection(emit(name, candidate, readManifest), name, diagnostic);
  assert(!existsSync(path(name + '.mjs')) && !existsSync(path(name + '.d.mts')));
}
refuseWire('wrong-wire-result', candidate => { candidate.hosts[1].result.optional_record = 1; }, untrusted);
refuseWire('wrong-wire-item-shape', candidate => {
  candidate.functions[1].body[3][2][2].item.fields[1] = 'u32';
}, 'scalar unit refused: functional optional record layout mismatch');
refuseWire('escaping-wire-result', candidate => {
  candidate.functions[1].result = {optional_record: 0};
  candidate.functions[1].body = ['call', reader, [['param', 0]]];
}, 'scalar unit refused: public Aeneas optional records are outside current admission');

const wire = await import(pathToFileURL(path('wire.mjs')));
const originalParse = JSON.parse;
const trace = [];
const late = new TypeError('late getter');
const task = id => ({id, completed: false, title: 'row'});
try {
  globalThis.localStorage.getItem = key => {
    trace.push(['getItem', key]);
    if (key === 'denied') throw new Error('storage unavailable');
    return key === 'missing' ? null : 'test snapshot';
  };
  const rowA = [task(3)], rowB = [task(42)];
  let calls = 0;
  JSON.parse = () => ({
    version: 1,
    next_id: 44,
    get tasks() {
      trace.push(['tasks', ++calls]);
      return calls <= 5 ? rowA : rowB;
    },
  });
  assert.equal(wire.read('missing', 0), 0);
  assert.equal(wire.read('denied', 0), 0);
  assert.equal(wire.read('present', 0), 42);
  assert.deepEqual(trace.splice(0), [
    ['getItem', 'missing'], ['getItem', 'denied'], ['getItem', 'present'],
    ...[1, 2, 3, 4, 5, 6, 7].map(call => ['tasks', call]),
  ]);

  calls = 0;
  JSON.parse = () => ({
    version: 1,
    next_id: 44,
    get tasks() { return ++calls < 7 ? rowA : []; },
  });
  assert.throws(() => wire.read('changed length', 0), {name: 'Error', message: 'Rust panic'});
  assert.equal(calls, 7);

  calls = 0;
  JSON.parse = () => ({
    version: 1,
    next_id: 44,
    get tasks() {
      if (++calls === 7) throw late;
      return rowA;
    },
  });
  assert.throws(() => wire.read('late', 0), error => error === late);
  assert.equal(calls, 7);
  calls = 0;
  assert.equal(wire.read('far', 4294967295), 0);
  assert.equal(calls, 6);
  assert.equal(wire.save('mixed', 123), undefined);
  assert.deepEqual(observed.at(-1), ['mixed', '{"version":1,"next_id":123,"tasks":[]}']);
} finally {
  JSON.parse = originalParse;
}

// The linked project supplies this declaration from a referenced Rust crate.
const externalRoot = 'TodoMvcModel.HostedFixture.equal';
const externalCallee = 'TodoMvcModel.js_dom.dom_text_eq';
const external = {...doc, records: [], hosts: [{
  name: externalCallee, symbol: 'dom_text_eq', parameters: ['str', 'str'], result: 'bool',
}], functions: [{
  name: externalRoot, parameters: ['str', 'str'], result: 'bool',
  body: ['call', externalCallee, [['param', 0], ['param', 1]]],
}]};
const externalManifest = {...manifest, roots: [externalRoot], exports: [{name: 'equal', function: 0}]};
requireProcessSuccess(emit('external-namespace', external, externalManifest), 'checked dependency host');
requireProcessSuccess(emit('external-repeat', external, externalManifest), 'repeat checked dependency host');
for (const extension of ['.mjs', '.d.mts'])
  assert.deepEqual(readFileSync(path('external-namespace' + extension)), readFileSync(path('external-repeat' + extension)));
const {equal} = await import(pathToFileURL(path('external-namespace.mjs')));
assert.equal(equal('🦀', '🦀'), true);
assert.equal(equal('é', 'e\u0301'), false);
const stripped = structuredClone(external);
stripped.hosts[0].name = 'TodoMvcModel.dom_text_eq';
stripped.functions[0].body[1] = stripped.hosts[0].name;
requireLeanRejection(emit('stripped-namespace', stripped, externalManifest), 'stripped dependency namespace', untrusted);
assert(!existsSync(path('stripped-namespace.mjs')) && !existsSync(path('stripped-namespace.d.mts')));

write('report.json', {
  complete: true,
  fixture: 'synthetic functional body using original authorized source declaration and checked browser host',
  artifacts: Object.fromEntries(['first.mjs', 'first.d.mts', 'wire.mjs', 'wire.d.mts',
    'private-values.mjs', 'private-values.d.mts', 'external-namespace.mjs', 'external-namespace.d.mts',
    'enum-match.mjs', 'enum-match.d.mts'].map(name => [name, digest(readFileSync(path(name)))])),
  checkedSource: digest(leanSource), originalLlbc: digest(llbcSource), observed, refusalCases: 29,
});
console.log(out);
