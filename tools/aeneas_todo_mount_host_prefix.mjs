// Check the storage-to-route prefix of the actual retained mount artifacts.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert([1, 8].includes(args.length), 'usage: aeneas_todo_mount_host_prefix.mjs LLBC_HANDOFF [STAGE HOST_DRAFT_STAGE LEAN CHECKED_TODODOM LLBC SOURCE_TARGET INTEGRATION_RECEIPT]');
const [handoffFile, stage, hosted, lean, checked, llbc, target, integrationReceipt] = args.map(arg => resolve(arg));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-mount-host-prefix-'));
console.log(out);
const read = path => readFileSync(path, 'utf8');
const json = path => JSON.parse(read(path));
const write = (file, value) => writeFileSync(join(out, file), value);
const sha = path => createHash('sha256').update(readFileSync(path)).digest('hex');
const save = () => write('report.json', JSON.stringify(report, null, 2) + '\n');
const report = { complete: false, cases: {}, commands: [] };
function invoke(label, bin, argv, environment = process.env) {
  const result = spawnSync(bin, argv, { cwd: out, env: environment, encoding: 'utf8', timeout: 120_000 });
  write(label + '.stdout', result.stdout ?? '');
  write(label + '.stderr', result.stderr ?? '');
  report.commands.push({ label, bin, argv, status: result.status, signal: result.signal, error: result.error?.message });
  save();
  return result;
}
const revision = invoke('revision', 'git', ['-C', root, 'rev-parse', 'HEAD']);
requireProcessSuccess(revision, 'mount prefix revision');
report.revision = revision.stdout.trim();

const handoff = json(handoffFile);
const browser = json(handoff.browserResults);
assert(browser.passed && browser.unchangedDuringRun);
const artifact = handoff.generatedArtifacts['todo-dom.mjs'];
assert.equal(sha(artifact.path), artifact.sha256);
const bindingsFile = handoff.approvedBindings.path;
assert.equal(sha(bindingsFile), handoff.approvedBindings.sha256);
const bindings = json(bindingsFile);
assert.deepEqual(bindings.imports.dom_read_json, ['./dom-checked.mjs', 'dom_read_json']);
assert.deepEqual(bindings.host_signatures.dom_read_json,
  [['text'], '?{version:u32,next_id:u32,tasks:[{id:u32,completed:bool,title:text}]}']);
const host = join(dirname(handoff.browserResults), 'web/dist/dom-checked.mjs');
assert.equal(sha(host), handoff.hostModule.sha256);
write('todo-dom.mjs', readFileSync(artifact.path));
write('dom-checked.mjs', readFileSync(host));
assert.equal(sha(join(out, 'todo-dom.mjs')), artifact.sha256);
assert.equal(sha(join(out, 'dom-checked.mjs')), handoff.hostModule.sha256);
report.inputs = { handoff: sha(handoffFile), browser: sha(handoff.browserResults), generatedJs: artifact.sha256,
  llbc: handoff.fullAppLlbc.sha256, bindings: sha(bindingsFile), host: sha(host) };

const { mount } = await import(pathToFileURL(join(out, 'todo-dom.mjs')));
const route = new Error('end of mount storage prefix');
const key = 'todos-rust-llbc';
function replay(label, expectedTrace, { raw = 'fixture', parse, storageError, expectedError = route } = {}) {
  const trace = [];
  const outcome = parse?.(trace);
  const originalParse = JSON.parse;
  const globals = new Map(['localStorage', 'window'].map(name => [name, Object.getOwnPropertyDescriptor(globalThis, name)]));
  try {
    Object.defineProperty(globalThis, 'localStorage', { configurable: true, value: {
      getItem(actual) {
        assert.equal(actual, key);
        trace.push('read');
        if (storageError) throw storageError;
        return raw;
      },
    } });
    Object.defineProperty(globalThis, 'window', { configurable: true, value: {
      location: { get hash() { trace.push('route'); throw route; } },
    } });
    JSON.parse = text => {
      trace.push('parse');
      return parse ? outcome : originalParse(text);
    };
    assert.throws(mount, error => error === expectedError);
    assert.deepEqual(trace, expectedTrace, label);
    report.cases[label] = { trace, outcome: expectedError === route ? 'route' : 'original exception' };
  } finally {
    JSON.parse = originalParse;
    for (const [name, original] of globals) {
      if (original) Object.defineProperty(globalThis, name, original);
      else delete globalThis[name];
    }
  }
}

// These receivers and getter returns are the objects observed through the real
// authorized wrapper. The next DOM effect is stopped at the route hash.
function observedSnapshot(trace, { changedVersion, changedTasks, badTitle, earlyError, lateError } = {}) {
  const saved = {};
  let versions = 0;
  let nextIds = 0;
  function checkedRow(label, id) {
    const result = {};
    const descriptors = {
      id: () => id,
      completed: () => true,
      title: () => {
        if (earlyError && versions === 1) throw earlyError;
        if (lateError && versions === 2) throw lateError;
        return badTitle ? 17 : ' valid ';
      },
    };
    for (const [field, observe] of Object.entries(descriptors)) {
      Object.defineProperty(result, field, { get() {
        assert.equal(this, result);
        trace.push(label + '.' + field);
        return observe();
      } });
    }
    return result;
  }
  const initial = [checkedRow('row', 1)];
  const replacement = [checkedRow('replacement', 2)];
  for (const [field, observe] of Object.entries({
    version: () => ++versions === 2 && changedVersion ? 2 : 1,
    next_id: () => [7, 9, 11, 13][nextIds++],
    tasks: () => changedTasks && versions === 2 ? replacement : initial,
  })) {
    Object.defineProperty(saved, field, { get() {
      assert.equal(this, saved);
      trace.push(field);
      return observe();
    } });
  }
  return saved;
}
const validation = ['read', 'parse', 'version', 'next_id', 'tasks', 'tasks', 'tasks', 'tasks',
  'row.id', 'row.completed', 'row.title'];
const validated = [...validation, 'tasks'];
const restore = [...validated, 'version', 'next_id', 'tasks', 'tasks'];
replay('missing', ['read', 'route'], { raw: null });
replay('malformed-json', ['read', 'parse', 'route'], { raw: '{' });
replay('storage-exception-recovers', ['read', 'route'], { storageError: new RangeError('storage unavailable') });
replay('invalid-shape-recovers', [...validation, 'route'], { parse: trace => observedSnapshot(trace, { badTitle: true }) });
replay('fresh-version-skips-row', [...validated, 'version', 'route'],
  { parse: trace => observedSnapshot(trace, { changedVersion: true }) });
replay('fresh-tasks-and-row-identity',
  [...restore, 'replacement.title', 'replacement.id', 'replacement.id', 'next_id',
    'replacement.id', 'replacement.completed', 'replacement.id', 'tasks', 'next_id', 'route'],
  { parse: trace => observedSnapshot(trace, { changedTasks: true }) });
const validationError = new RangeError('validation getter');
replay('validation-exception-identity', validation,
  { parse: trace => observedSnapshot(trace, { earlyError: validationError }), expectedError: validationError });
const restoreError = new TypeError('restore getter');
replay('late-type-error-skips-route', [...restore, 'row.title'],
  { parse: trace => observedSnapshot(trace, { lateError: restoreError }), expectedError: restoreError });

const oversizedIndex = new RangeError('index of replacement array');
replay('replacement-array-length-exceeds-u32',
  ['read', 'parse', 'version', 'next_id', 'tasks', 'tasks', 'tasks', 'version', 'next_id',
    'tasks', 'length:4294967296', 'tasks', 'length:4294967296', 'index:0'],
  { expectedError: oversizedIndex, parse: trace => {
    const initial = [];
    let restoring = false;
    let versions = 0;
    const replacement = new Proxy([], { get(target, field, receiver) {
      if (field === 'length') {
        trace.push('length:4294967296');
        return 2 ** 32;
      }
      if (field === '0') {
        trace.push('index:0');
        throw oversizedIndex;
      }
      return Reflect.get(target, field, receiver);
    } });
    assert(Array.isArray(replacement));
    return {
      get version() {
        trace.push('version');
        restoring = ++versions > 1;
        return 1;
      },
      get next_id() {
        trace.push('next_id');
        return 3;
      },
      get tasks() {
        trace.push('tasks');
        return restoring ? replacement : initial;
      },
    };
  } });

if (hosted) {
  const previous = json(integrationReceipt);
  assert(previous.complete);
  const source = join(checked, 'TodoDom.lean');
  assert.equal(sha(source), previous.inputs.leanSource);
  assert.equal(sha(join(checked, 'TodoDom.olean')), previous.inputs.sourceObjects.TodoDom);
  assert.equal(sha(llbc), report.inputs.llbc);
  assert.equal(json(target).llbc_sha256, sha(llbc));
  assert.equal(json(target).lean_sha256, sha(source));
  assert.equal(sha(join(stage, 'ExportAeneasScalar.olean')), previous.inputs.exporter);
  report.inputs.leanSource = sha(source);
  report.inputs.leanObject = sha(join(checked, 'TodoDom.olean'));
  report.inputs.sourceTarget = sha(target);
  report.inputs.exporter = sha(join(stage, 'ExportAeneasScalar.olean'));
  report.inputs.hostedDraftExporter = sha(join(hosted, 'ExportAeneasScalar.olean'));
  const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
  const originalEnv = { ...process.env, LEAN_PATH: [out, checked, stage, process.env.LEAN_PATH].filter(Boolean).join(':') };
  const mountProof = 'AeneasTodoMountRead.lean';
  const codecProof = 'AeneasTodoSnapshotCodec.lean';
  for (const proof of [mountProof, codecProof]) write(proof, read(join(root, 'tools/fixtures', proof)));
  requireLeanSuccess(invoke('exact-mount-source', lean,
    [...kernel, '-o', join(out, 'AeneasTodoMountRead.olean'), join(out, mountProof)], originalEnv),
  'exact mount caller and literal bytes', 'Checked the original mount storage read and exact key bytes');
  const checkedCodec = invoke('explicit-read-result-codec', lean, [...kernel, join(out, codecProof)], originalEnv);
  requireLeanSuccess(checkedCodec, 'authorized observation codec',
    "'AeneasTodoSnapshotCodec.checked_host_some_matches_nested_fields' ");
  report.inputs.mountProof = sha(join(out, mountProof));
  report.inputs.codecProof = sha(join(out, codecProof));
  const inventory = [{ name: 'TodoMvcModel.dom_read_json', symbol: 'dom_read_json' }];
  write('read-inventory.json', JSON.stringify(inventory));
  report.inputs.readInventory = sha(join(out, 'read-inventory.json'));
  write('duplicate-read-inventory.json', JSON.stringify([...inventory, ...inventory]));
  const flags = ['--source-target64', target, llbc, source, '--borrowed-text', '--vector-append',
    '--private-product-results', '--private-vector-parameters', '--private-enum-parameters', '--private-optional-u32',
    '--private-vector-length', '--private-enum-result', '--private-enum-match', '--private-str-literals',
    '--private-optional-record', '--private-optional-u32-match', '--private-vector-index', '--private-nested-optional-record'];
  function refuse(label, compilationStage, extra, message) {
    const driver = join(out, label + '-driver.lean');
    const argv = ['TodoDom', 'TodoMvcModel.mount', label + '.json', label + '.lean', label + '.json',
      '--closed-calls', ...flags, ...extra];
    write(label + '-driver.lean', [
      'import TodoDom', 'import ExportAeneasScalar', 'open Lean Elab Command', 'run_cmd do',
      '  let code ← liftIO (AeneasExport.fromEnvironment (← getEnv) [' + argv.map(v => JSON.stringify(v)).join(', ') + '])',
      '  unless code == 0 do throwError "unexpected exporter response"', '',
    ].join('\n'));
    const env = { ...process.env, LEAN_PATH: [checked, compilationStage, stage, process.env.LEAN_PATH].filter(Boolean).join(':') };
    const result = invoke(label, lean, [...kernel, driver], env);
    assert.equal(requireLeanRejection(result, label).trimEnd(), driver + ':4:0: error: ' + message);
    assert(!existsSync(join(out, label + '.json')) && !existsSync(join(out, label + '.lean')));
    return message;
  }
  report.admission = {
    ordinary: refuse('ordinary', stage, [], 'source has no unfolding theorem: TodoMvcModel.dom_read_json'),
    authorizedShapeInDraft: refuse('draft', hosted, ['--host-declarations', join(out, 'read-inventory.json')],
      'structural functional host results require a separate checked boundary'),
    duplicateInventory: refuse('duplicate', hosted, ['--host-declarations', join(out, 'duplicate-read-inventory.json')],
      'invalid or duplicate functional host binding'),
  };
}
report.complete = true;
save();
