// Bounded source replay and native/Core/Oxc validation of the checked storage prefix.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { copyFileSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';
import { checkMountLiveObservationJoin } from './aeneas_mount_restore_certificate.mjs';

assert([10, 11, 12].includes(process.argv.length),
  'usage: aeneas_mount_restore_prefix.mjs LEAN LEAN_PATH_FILE LINKED_TODODOM LLBC WIRE_HANDOFF PRIVATE_MOUNT_JSON LINKAGE_RECEIPT CARGO_TARGET [FRESH_SOURCE_PROVENANCE [EXACT_RUST_SOURCE]]');
const [lean, imports, linked, llbc, handoffFile, document, linkage, cargo, provenance, rustSource] =
  process.argv.slice(2).map(arg => resolve(arg));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-mount-restore-prefix-'));
const file = name => join(out, name);
const read = path => readFileSync(path, 'utf8');
const json = path => JSON.parse(read(path));
const stamp = path => {
  const bytes = readFileSync(path);
  return {sha256: createHash('sha256').update(bytes).digest('hex'), bytes: bytes.length};
};
console.log(out);

const handoff = json(handoffFile);
const bindings = handoff.approvedBindings.path;
const fresh = handoff.kind === 'fresh-original-todomvc';
const checkedHost = fresh ? handoff.hostModule.path : join(dirname(handoff.browserResults), 'web/dist/dom-checked.mjs');
const leanSource = join(linked, 'TodoDomLinked.lean');
const leanObject = join(linked, 'TodoDomLinked.olean');
const pinned = json(linkage).linkedTodoDom;
const artifacts = {lean: stamp(leanSource), leanObject: stamp(leanObject), llbc: stamp(llbc), bindings: stamp(bindings)};
const target = json(document).private_aeneas_result.source_target;
if (!fresh) assert(json(handoff.browserResults).passed);
assert.equal(stamp(checkedHost).sha256, handoff.hostModule.sha256);
assert.equal(artifacts.bindings.sha256, handoff.approvedBindings.sha256);
assert.equal(artifacts.llbc.sha256, handoff.fullAppLlbc.sha256);
assert.equal(artifacts.llbc.sha256, target.llbc_sha256);
assert.equal(artifacts.lean.sha256, target.lean_sha256);
assert.equal(artifacts.lean.sha256, pinned.leanSourceSha256);
assert.equal(artifacts.leanObject.sha256, pinned.leanObjectSha256);

const proof = 'AeneasMountRestoreReplay.lean';
const witness = file('restore-witness.json');
writeFileSync(file('artifacts.json'), JSON.stringify(artifacts));
copyFileSync(join(root, 'tools/fixtures', proof), file(proof));
const env = {...process.env,
  LEAN_PATH: [out, linked, read(imports).trim()].join(delimiter),
  AENEAS_RESTORE_WITNESS: witness, AENEAS_RESTORE_ARTIFACTS: file('artifacts.json'),
  AENEAS_RESTORE_LEAN: leanSource, AENEAS_RESTORE_LEAN_OBJECT: leanObject,
  AENEAS_RESTORE_LLBC: llbc, AENEAS_RESTORE_BINDINGS: bindings,
  AENEAS_RESTORE_DOCUMENT: document, AENEAS_RESTORE_OUTPUT: out,
  CARGO_INCREMENTAL: '0', CARGO_PROFILE_DEV_DEBUG: '0',
};
const report = {complete: false, artifacts, document: stamp(document), checks: []};
const save = () => writeFileSync(file('report.json'), JSON.stringify(report, null, 2) + '\n');
function invoke(label, executable, args, extra = {}) {
  const result = spawnSync(executable, args, { cwd: root, env: {...env, ...extra},
    encoding: 'utf8', timeout: 120000, maxBuffer: 16 * 1024 * 1024 });
  writeFileSync(file(label + '.stdout'), result.stdout ?? '');
  writeFileSync(file(label + '.stderr'), result.stderr ?? '');
  report.checks.push({label, executable, args, status: result.status, signal: result.signal, error: result.error?.message});
  save();
  return result;
}
const revision = invoke('revision', 'git', ['rev-parse', 'HEAD']);
requireProcessSuccess(revision, 'restore adapter revision');
report.revision = revision.stdout.trim();
const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out, file(proof)];
const ledger = 'Checked original Aeneas storage dispatch, key, and route operand';
requireLeanSuccess(invoke('derive', lean, kernel, {AENEAS_RESTORE_MODE:'emit'}), 'mount storage witness', ledger);
requireLeanSuccess(invoke('replay', lean, kernel), 'exact mount storage replay', ledger);
const forged = json(witness);
forged.restore = 'TodoMvcModel.todo.new_model';
writeFileSync(file('forged.json'), JSON.stringify(forged));
assert.match(requireLeanRejection(invoke('substitution', lean, kernel, {
  AENEAS_RESTORE_WITNESS:file('forged.json'),
}), 'wrong restore callee'), /differs from exact checked witness bytes/);

requireProcessSuccess(invoke('core-and-emit', 'cargo', ['test', '--locked', '--offline', '--manifest-path',
  'emitter/Cargo.toml', '--target-dir', cargo, '--lib', 'unchanged_mount_wire_restore_prefix_uses_shared_targets',
  '--', '--ignored']), 'original mount storage prefix in Core and Oxc');
requireProcessSuccess(invoke('native-build', 'rustc', ['--edition=2024', '--cfg', 'native_oracle',
  '-C', 'overflow-checks=on', 'tools/llbc_wire_restore_integration_fixture.rs', '-o', file('native')]), 'native unchanged restore');
const native = invoke('native', file('native'), []);
requireProcessSuccess(native, 'native restore cases');
writeFileSync(file('native-results.txt'), native.stdout);
copyFileSync(checkedHost, file('dom-checked.mjs'));
copyFileSync(join(root, 'emitter/src/aeneas_restore_prefix/runtime.mjs'), file('runtime.mjs'));
requireProcessSuccess(invoke('oxc-runtime', process.execPath, [file('runtime.mjs')]), 'live and stable restore');

report.witness = stamp(witness);
report.javascript = stamp(file('restore-prefix.mjs'));
report.declarations = stamp(file('restore-prefix.d.mts'));
if (provenance) {
  const source = json(provenance);
  const rust = stamp(rustSource ?? join(root, 'src/todo.rs'));
  assert.equal(source.sourceRust, rust.sha256);
  assert.equal(source.linkedObject, artifacts.leanObject.sha256);
  const joined = invoke('source-effect-locations', process.execPath, [
    join(root, 'tools/aeneas_restore_borrow_match.mjs'), llbc, provenance, file('borrow-match.json'),
  ]);
  requireProcessSuccess(joined, 'original source sites and relocated Core effects');
  writeFileSync(file('source-effect-locations.json'), joined.stdout);
  const match = JSON.parse(joined.stdout);
  const live = json(file('live-observations.json'));
  assert.equal(live.leanObjectSha256, artifacts.leanObject.sha256);
  assert.equal(live.javascriptSha256, report.javascript.sha256);
  assert.equal(live.declarationsSha256, report.declarations.sha256);
  checkMountLiveObservationJoin(source, match, live);
  const forgedLocation = structuredClone(live);
  const lookup = forgedLocation.hostFailures.find(attempt => attempt.stop.phase === 'lookup_length');
  const guard = live.returned.observations.find(observation => observation.phase === 'guard_length');
  Object.assign(lookup.stop, {llbcSite: guard.llbcSite, core: guard.core});
  Object.assign(lookup.observations.at(-1), {llbcSite: guard.llbcSite, core: guard.core});
  assert.throws(() => checkMountLiveObservationJoin(source, match, forgedLocation),
    /failed observation differs from the source-matched Core location or request/);
  requireProcessSuccess(invoke('restore-cleanup', 'cargo', ['test', '--locked', '--offline',
    '--manifest-path', 'emitter/Cargo.toml', '--target-dir', cargo, '--lib',
    'retained_restore_retires_its_live_private_accumulator_on_wire_exceptions', '--', '--ignored'],
  {LLBC_MODEL_CLEANUP_RESTORE: llbc}), 'ordered allocation-only restore cleanup');

  const capProof = 'CoreVectorAppend.lean';
  copyFileSync(join(root, 'proof', capProof), file(capProof));
  const stable = 'AeneasTodoRestoreObservations.lean';
  copyFileSync(join(root, 'tools/fixtures', stable), file(stable));
  const bounded = ['-j1', '-M3072', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
  requireLeanSuccess(invoke('append-operation', lean, [...bounded, '-o', file('CoreVectorAppend.olean'),
    file(capProof)]), 'checked owned append', 'CoreVectorAppend.capacity_mode_keeps_distinct_failure');
  requireLeanSuccess(invoke('stable-source', lean, [...bounded, '-o', file('AeneasTodoRestoreObservations.olean'),
    file(stable)]), 'conditional stable source agreement', 'AeneasTodoRestoreObservations.stable_mount_restore');
  const certificate = {
    format: 'aeneas-scoped-mount-restore-conjunction-v1',
    original: {
      ...artifacts, rust, checkedHost: stamp(checkedHost), sourceProvenance: stamp(provenance),
      privateMountDocument: report.document,
    },
    stableSource: {
      theorem: 'AeneasTodoRestoreObservations.stable_mount_restore',
      sourceEquation: report.witness,
      proof: stamp(file(stable)),
      checkedObject: stamp(file('AeneasTodoRestoreObservations.olean')),
    },
    orderedLiveEffects: {
      evaluator: {
        unit: stamp(join(root, 'crates/core-ir/src/lib.rs')),
        wire: stamp(join(root, 'crates/core-ir/src/host.rs')),
      },
      locations: stamp(file('source-effect-locations.json')),
      executedPrefixes: stamp(file('live-observations.json')),
      cleanupCheck: stamp(file('restore-cleanup.stdout')),
      oxcCheck: stamp(file('oxc-runtime.stdout')),
      forgedLocationRefused: true,
    },
    target: {javascript: report.javascript, declarations: report.declarations},
  };
  writeFileSync(file('mount-restore-certificate.json'), JSON.stringify(certificate, null, 2) + '\n');
  report.conjunctiveCertificate = stamp(file('mount-restore-certificate.json'));
}
report.complete = true;
save();
