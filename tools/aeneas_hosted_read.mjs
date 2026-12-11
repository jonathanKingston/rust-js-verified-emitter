// Kernel-check and emit a scoped caller of the original opaque storage host.
// LEAN_PATH must include the staged compiler proof modules and pinned Aeneas.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {copyFileSync, existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {delimiter, join, resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireKernelFalseClaim, requireLeanRejection, requireLeanSuccess, requireProcessSuccess} from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert.equal(args.length, 6, 'expected LEAN EMITTER LLBC LINKED_LEAN APPROVED_BINDINGS CHECKED_DOM');
const [lean, emitter, llbc, linked, bindings, host] = args.map(arg => resolve(arg));
assert(process.env.LEAN_PATH, 'include the pinned proof modules in LEAN_PATH');
const out = mkdtempSync(join(tmpdir(), 'aeneas-hosted-read-'));
const path = name => join(out, name);
const write = (name, contents) => writeFileSync(path(name), contents);
const json = (name, contents) => write(name, JSON.stringify(contents));
const read = name => readFileSync(path(name), 'utf8');
const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const env = {...process.env, TMPDIR: out, LEAN_PATH: [out, process.env.LEAN_PATH].join(delimiter)};
const moduleName = 'TodoDomLinked';
const root = 'TodoMvcModel.checked_wire_read';
const llbcSource = readFileSync(llbc, 'utf8');
const [{key, value}] = JSON.parse(llbcSource).translated.target_information;
assert.equal(value.target_pointer_size, 8);
const leanSource = readFileSync(linked, 'utf8') + `
namespace TodoMvcModel
def checked_wire_read (key : Str) : Result U32 := do
  let loaded ← dom_read_json key
  match loaded with
  | none => .ok 0#u32
  | some snapshot => .ok snapshot.next_id
end TodoMvcModel
`;
const sourceFile = path(moduleName + '.lean');
write(moduleName + '.lean', leanSource);
json('source-target.json', {
  version: 1, module_name: moduleName, target_key: key, pointer_bytes: 8, lean_pointer_bits: 64,
  llbc_sha256: hash(llbcSource), llbc_bytes: Buffer.byteLength(llbcSource),
  lean_sha256: hash(leanSource), lean_bytes: Buffer.byteLength(leanSource),
});
json('hosts.json', [{name: 'TodoMvcModel.dom_read_json', symbol: 'dom_read_json'}]);
json('manifest.json', {
  roots: [root], exports: [{name: 'read', function: 0}], boundary: 'checked_rust_text',
  source_artifacts: {module_name: moduleName, llbc: llbcSource, lean_module: leanSource},
});
function invoke(label, command, args) {
  const result = spawnSync(command, args, {cwd: out, env, encoding: 'utf8', timeout: 120000});
  write(label + '.log', (result.stdout ?? '') + (result.stderr ?? ''));
  return result;
}
function kernel(label, flags, memory = 4096) {
  return invoke(label, lean, ['-j1', '-M' + memory, '-DElab.async=false', '-DwarningAsError=true',
    '--root=' + out, ...flags]);
}
function driver(label, extra, reference, sourceRoot = root) {
  const options = [moduleName, sourceRoot, label + '.json', label + '-proof.lean', reference,
    '--closed-calls', '--source-target64', 'source-target.json', llbc, sourceFile, '--borrowed-text', ...extra];
  const name = label + '-driver.lean';
  write(name, [
    'import ' + moduleName, 'import ExportAeneasScalar', 'open Lean Elab Command', 'run_cmd do',
    '  let code ← liftIO (AeneasExport.fromEnvironment (← getEnv) ' + JSON.stringify(options) + ')',
    '  unless code == 0 do throwError "export failed"', '  logInfo "Hosted read export complete"', '',
  ].join('\n'));
  return kernel(label + '-export', [path(name)]);
}
requireProcessSuccess(kernel('source', ['-o', path(moduleName + '.olean'), sourceFile], 8192), 'checked source');
const hosted = ['--host-wire-records', '--host-declarations', 'hosts.json'];
for (const label of ['read', 'repeat']) {
  requireLeanSuccess(driver(label, hosted, label + '.json'), label, 'Hosted read export complete');
  const log = requireLeanSuccess(kernel(label + '-proof', [path(label + '-proof.lean')]), label + ' certificate',
    'AeneasCallsArtifact.json_matches');
  assert.match(log, /source_eq0.*TodoMvcModel\.dom_read_json/);
  assert.match(log, /callee_eq0.*TodoMvcModel\.dom_read_json/);
  requireProcessSuccess(invoke(label + '-emit', emitter, ['aeneas', path(label + '.json'), path('manifest.json'),
    path(label + '.mjs'), '--host-bindings', bindings]), label + ' Core/Oxc');
}
for (const extension of ['.json', '.mjs', '.d.mts']) assert.equal(read('read' + extension), read('repeat' + extension));

const refusal = driver('no-authority', ['--host-wire-records'], 'no-authority.json');
assert.match(requireLeanRejection(refusal, 'missing host authority'), /host wire record lowering requires authorized host declarations/);
assert(!existsSync(path('no-authority.json')));

assert.match(read('read.json'), /\["ret",\["literal",0\]\]/);
write('forged.json', read('read.json').replace('["ret",["literal",0]]', '["ret",["literal",1]]'));
requireLeanSuccess(driver('forgery', hosted, 'forged.json'), 'byte forgery certificate export', 'Hosted read export complete');
requireKernelFalseClaim(kernel('forgery-proof', [path('forgery-proof.lean')]), 'forged exact bytes');

// Prove the unchanged cleanup loop and its closed callees against the same
// source. Its private interface never escapes as a JavaScript export.
const cleanup = 'TodoMvcModel.view.remove_remaining_loop';
json('cleanup-hosts.json', ['dom_next_sibling', 'dom_remove'].map(symbol =>
  ({name: 'TodoMvcModel.js_dom.' + symbol, symbol})));
requireLeanSuccess(driver('cleanup', [
  '--private-product-results', '--host-wire-records', '--host-declarations', 'cleanup-hosts.json',
], 'cleanup.json', cleanup), 'cleanup export', 'Hosted read export complete');
const cleanupDoc = JSON.parse(read('cleanup.json')).private_aeneas_result;
assert.equal(cleanupDoc.functions[0].name, cleanup);
assert.equal(cleanupDoc.functions[0].body[0], 'loop');
assert.equal(cleanupDoc.functions[0].body[4][0], 'match_optional_record');
const cleanupLog = requireLeanSuccess(kernel('cleanup-proof', [path('cleanup-proof.lean')], 8192),
  'unchanged cleanup certificate', 'AeneasCallsArtifact.json_matches');
for (let index = 0; index < cleanupDoc.functions.length; index++) {
  assert(cleanupLog.includes('AeneasCallsArtifact.callee_eq' + index + "'"));
  assert(cleanupLog.includes('AeneasCallsArtifact.source_eq' + index + "'"));
}

copyFileSync(host, path('dom-checked.mjs'));
const {read: readSnapshot} = await import(pathToFileURL(path('read.mjs')));
const cases = new Map([['present', '{"version":1,"next_id":4294967295,"tasks":[]}'], ['bad', '{']]);
globalThis.localStorage = {getItem: request => cases.get(request) ?? null};
const values = ['present', 'absent', 'bad'].map(request => readSnapshot(request));
assert.deepEqual(values, [4294967295, 0, 0]);
json('report.json', {
  complete: true, source: hash(leanSource), originalLlbc: hash(llbcSource), values,
  artifacts: Object.fromEntries(['read.json', 'read.mjs', 'read.d.mts', 'cleanup.json'].map(name => [name, hash(read(name))])),
  positiveCertificates: 3, cleanupSourceClaims: cleanupDoc.functions.length, refusals: 2,
});
console.log(out);
