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
write('report.json', {
  complete: true,
  fixture: 'synthetic functional body using original authorized source declaration and checked browser host',
  artifacts: Object.fromEntries(['first.mjs', 'first.d.mts'].map(name => [name, digest(readFileSync(path(name)))])),
  checkedSource: digest(leanSource), originalLlbc: digest(llbcSource), observed, refusalCases: 8,
});
console.log(out);
