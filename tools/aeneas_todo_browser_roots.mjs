// Focused browser-root probes against the retained, checked Aeneas extraction.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdtempSync, readFileSync, readdirSync, statSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { requireClosedCompletion } from './aeneas_completion.mjs';
import { requireEnumCompletion, requireEnumResultConversion } from './aeneas_enum_checks.mjs';
import { requireKernelFalseClaim, requireLeanRejection, requireLeanSuccess, requireProcessSuccess } from './lean_rejection.mjs';

const args = process.argv.slice(2);
assert([6, 7, 8, 9].includes(args.length),
  'usage: aeneas_todo_browser_roots.mjs STAGE BUNDLE LEAN CHECKED_BROWSER LLBC CORE_OPTION_LEAN [CORE_VECTOR_LENGTH_LEAN [CORE_OPTIONAL_RECORD_LEAN [CORE_VECTOR_INDEX_LEAN]]]');
const [stage, bundle, lean, checked, llbc, coreOption, coreLength, coreOptionalRecord, coreVectorIndex] = args.map(path => resolve(path));
const root = fileURLToPath(new URL('..', import.meta.url));
const out = mkdtempSync(join(tmpdir(), 'aeneas-todo-browser-roots-'));
console.log(out);

const lake = join(bundle, 'backends/lean/.lake');
const base = join(lake, 'build/lib/lean');
const packages = readdirSync(join(lake, 'packages')).sort()
  .map(name => join(lake, 'packages', name, '.lake/build/lib/lean')).filter(existsSync);
const env = {
  ...process.env,
  LEAN_PATH: [out, checked, stage, base, ...packages, process.env.LEAN_PATH].filter(Boolean).join(':'),
};
const kernel = ['-j1', '-M4096', '-DElab.async=false', '-DwarningAsError=true', '--root=' + out];
const read = file => readFileSync(file, 'utf8');
const json = file => JSON.parse(read(file));
const sha = file => createHash('sha256').update(readFileSync(file)).digest('hex');
const accepted = json(join(checked, 'accepted.json'));
const manifestFile = join(checked, 'input-manifest.json');
const manifest = json(manifestFile);
assert(accepted.complete && accepted.checks.every(entry => entry.status === 0 && entry.fresh_object));
assert.equal(accepted.decl_count, manifest.decl_count);
assert.equal(accepted.external_axioms, manifest.external_axioms);
assert.equal(sha(manifestFile), accepted.manifest);
assert.equal(sha(llbc), manifest.input);
assert.equal(sha(join(checked, 'TodoDom.lean')), manifest.generated);
assert.equal(manifest.generated, accepted.generated);
assert.equal(sha(join(checked, 'Completion.lean')), manifest.completion);
for (const module of ['TodoDom', 'Completion']) {
  assert.equal(sha(join(checked, module + '.olean')), accepted.objects[module]);
}
const sidecars = [];
for (const [name, digest] of Object.entries(manifest.aeneas_import_companions)) {
  // Release bundles may omit Lake's cache metadata. Match the imported object bytes.
  if (name.endsWith('.hash') && !existsSync(join(base, name))) sidecars.push(name);
  else assert.equal(sha(join(base, name)), digest);
}

const report = {
  complete: false, commands: [], roots: {}, browser: checked,
  inputs: { manifest: sha(manifestFile), llbc: sha(llbc), source: accepted.generated, objects: accepted.objects,
    translator: manifest.binary, externalAxioms: manifest.external_axioms, missingLakeSidecars: sidecars,
    lean: sha(lean), exporter: sha(join(stage, 'ExportAeneasScalar.olean')), optionProof: sha(coreOption) },
};
const save = () => writeFileSync(join(out, 'report.json'), JSON.stringify(report, null, 2) + '\n');
function invoke(label, program, argv) {
  const result = spawnSync(program, argv, { cwd: out, env, encoding: 'utf8', timeout: 120_000, maxBuffer: 16 * 1024 * 1024 });
  for (const stream of ['stdout', 'stderr'])
    writeFileSync(join(out, label + '.' + stream), result[stream] ?? '');
  report.commands.push({ label, program, argv, status: result.status, signal: result.signal, error: result.error?.message });
  save();
  return result;
}
const runLean = (label, file, flags = []) => invoke(label, lean, [...kernel, ...flags, file]);
report.revision = invoke('revision', 'git', ['-C', root, 'rev-parse', 'HEAD']).stdout.trim();
assert.match(report.revision, /^[a-f0-9]{40}$/);

function exportRoot(label, name, flags, refusal, module = 'TodoDom') {
  const driver = join(out, label + '-driver.lean');
  const document = label + '.json';
  const certificate = label + '-proof.lean';
  const options = [module, 'TodoMvcModel.' + name, document, certificate, document, '--closed-calls', ...flags];
  writeFileSync(driver, [
    'import TodoDom',
    'import ExportAeneasScalar',
    'open Lean Elab Command',
    'run_cmd do',
    '  let env ← getEnv',
    '  let code ← liftIO (AeneasExport.fromEnvironment env [' + options.map(s => JSON.stringify(s)).join(', ') + '])',
    '  unless code == 0 do throwError "unexpected exporter code {code}"',
    '  logInfo "Aeneas export completed"',
    '',
  ].join('\n'));
  const result = runLean(label + '-export', driver);
  if (refusal) {
    const diagnostic = requireLeanRejection(result, label);
    assert.equal(result.stderr, '');
    assert.equal(diagnostic.trimEnd(), driver + ':4:0: error: ' + refusal);
    assert(!existsSync(join(out, document)) && !existsSync(join(out, certificate)));
    return refusal;
  }
  requireLeanSuccess(result, label, 'Aeneas export completed');
  return [join(out, document), join(out, certificate)];
}

const privateModes = ['--borrowed-text', '--vector-append', '--private-product-results',
  '--private-vector-parameters', '--private-enum-parameters'];
const optionRefusal = 'unsupported functional type: Option Aeneas.Std.U32';
const nextRefusals = {
  mount: 'unsupported functional type: Option TodoMvcModel.todo.Snapshot',
  on_event: 'unsupported functional type: Aeneas.Std.core.result.Result TodoMvcModel.Action Unit',
  unmount: 'unsupported or erased nominal functional type: Aeneas.Std.Usize',
};
const privateOption = '--private-optional-u32';
for (const name of Object.keys(nextRefusals)) {
  report.roots[name] = {
    ordinary: exportRoot(name, name, [], optionRefusal),
    private: exportRoot(name + '-private', name, privateModes, optionRefusal),
    optionalU32: exportRoot(name + '-option', name, [...privateModes, privateOption], nextRefusals[name]),
  };
}
const privateEnumResult = '--private-enum-result';
report.roots.on_event.enumResult = exportRoot('on-event-result', 'on_event',
  [...privateModes, privateOption, privateEnumResult], 'functional fieldless enum matcher requires separate lowering');
report.roots.on_event.enumMatch = exportRoot('on-event-enum-dispatch', 'on_event',
  [...privateModes, privateOption, privateEnumResult, '--private-enum-match'], [
    'unsupported scalar expression: Lean.Expr.app',
    '  (Lean.Expr.app (Lean.Expr.const `Aeneas.Std.toStr []) (Lean.Expr.lit (Lean.Literal.strVal ".new-todo")))',
    '  (Lean.Expr.const `TodoMvcModel.add._proof_2 [])',
  ].join('\n'));
const literalMode = '--private-str-literals';
const eventModes = [...privateModes, privateOption, privateEnumResult, '--private-enum-match', literalMode];
const missingElement = 'unsupported functional type: Option TodoMvcModel.js_dom.Element';
report.roots.on_event.strLiteral = exportRoot('on-event-str-literal', 'on_event', eventModes, missingElement);
report.roots.add = { strLiteral: exportRoot('add-str-literal', 'add', eventModes, missingElement) };
report.roots.target_id = { strLiteral: exportRoot('target-id-str-literal', 'target_id', eventModes, missingElement) };
report.roots.mount.strLiteral = exportRoot('mount-str-literal', 'mount', [...privateModes, privateOption, literalMode],
  nextRefusals.mount);
const privateOptionalRecord = '--private-optional-record';
const elementModes = [...eventModes, privateOptionalRecord];
const opaqueElementHost = 'source has no unfolding theorem: TodoMvcModel.js_dom.dom_closest';
report.roots.on_event.optionalRecord = exportRoot('on-event-optional-record', 'on_event', elementModes,
  'functional optional u32 matcher requires separate lowering');
report.roots.add.optionalRecord = exportRoot('add-optional-record', 'add', elementModes,
  'source has no unfolding theorem: TodoMvcModel.alloc.string.String.as_str');
report.roots.target_id.optionalRecord = exportRoot('target-id-optional-record', 'target_id', elementModes, opaqueElementHost);
report.closestWithOptionalRecord = exportRoot('closest-optional-record', 'js_dom.Event.closest', elementModes, opaqueElementHost);
const [elementDocument, elementCertificate] = exportRoot('element-sentinel', 'js_dom.optional_element',
  ['--private-product-results', privateOptionalRecord]);
const elementEnvelope = json(elementDocument);
assert.deepEqual(Object.keys(elementEnvelope), ['private_aeneas_result']);
const elementUnit = elementEnvelope.private_aeneas_result;
assert.deepEqual(elementUnit.records, [{ name: 'TodoMvcModel.js_dom.Element', fields: [{ name: 'raw', ty: 'u32' }] }]);
assert.deepEqual(elementUnit.functions, [{
  name: 'TodoMvcModel.js_dom.optional_element', parameters: ['u32'], result: { optional_record: 0 },
  body: ['branch', ['equal', ['param', 0], ['literal', 0]], ['ret', ['optional_record_none', 0]],
    ['ret', ['optional_record_some', 0, ['u32'], ['record', 0, [['param', 0]]]]]],
}]);
requireClosedCompletion(runLean('element-sentinel-proof', elementCertificate), read(elementCertificate),
  'unchanged TodoMVC element sentinel', 1);
report.elementSentinel = { document: sha(elementDocument), certificate: sha(elementCertificate) };

const u32MatchModes = [...elementModes, '--private-optional-u32-match'];
const opaqueStringView = 'source has no unfolding theorem: TodoMvcModel.alloc.string.String.as_str';
report.roots.on_event.optionalU32Match = exportRoot('on-event-optional-u32-match', 'on_event', u32MatchModes, opaqueStringView);
report.roots.change = { optionalU32Match: exportRoot('change-optional-u32-match', 'change', u32MatchModes, opaqueElementHost) };
report.roots.click = { optionalU32Match: exportRoot('click-optional-u32-match', 'click', u32MatchModes,
  'unsupported or erased nominal functional type: Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize') };
const conversion = 'Action.Insts.CoreConvertTryFromU32Tuple.try_from';
const [actionDocument, actionCertificate] = exportRoot('action-conversion', conversion,
  ['--private-product-results', privateEnumResult]);
const actionEnvelope = json(actionDocument);
assert.deepEqual(Object.keys(actionEnvelope), ['private_aeneas_result']);
const actionUnit = actionEnvelope.private_aeneas_result;
const actionTags = [0, 1, 2, 3, 4, 5, 6];
assert.deepEqual(actionUnit.enums, [{ name: 'TodoMvcModel.Action', discriminants: actionTags }]);
assert.deepEqual(actionUnit.functions.map(fn => fn.name), ['TodoMvcModel.' + conversion]);
requireEnumResultConversion(actionUnit.functions[0], actionTags);
requireEnumCompletion(runLean('action-conversion-proof', actionCertificate), read(actionCertificate),
  actionUnit, 'unchanged TodoMVC action conversion');
report.actionConversion = { document: sha(actionDocument), certificate: sha(actionCertificate), tags: actionTags };

const dispatchFixture = join(root, 'tools/fixtures/AeneasTodoActionDispatch.lean');
const dispatchProof = join(out, 'ActionDispatch.lean');
writeFileSync(dispatchProof, readFileSync(dispatchFixture));
const dispatch = runLean('action-tag-dispatch-proof', dispatchProof);
requireLeanSuccess(dispatch, 'unchanged TodoMVC action dispatch tags',
  "'TodoActionDispatchEvidence.action_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound]");
assert.match(dispatch.stdout, /^'TodoActionDispatchEvidence.unobserved_tag' depends on axioms: \[propext, Quot.sound\]$/m);
report.actionDispatchProof = sha(dispatchProof);

const selectorProof = join(out, 'SelectorLiteral.lean');
writeFileSync(selectorProof, readFileSync(join(root, 'tools/fixtures/AeneasTodoSelectorLiteral.lean')));
const selector = runLean('add-selector-literal-proof', selectorProof);
requireLeanSuccess(selector, 'original TodoMVC add selector', 'Checked the original TodoMVC add selector bytes');
assert.match(selector.stdout, /^'TodoSelectorLiteralEvidence.selector_bytes' depends on axioms: \[propext, Classical.choice, Quot.sound\]$/m);
report.addSelectorBytesProof = sha(selectorProof);

const target = json(llbc).translated.target_information;
assert.equal(target.length, 1);
assert.equal(target[0].value.target_pointer_size, 8);
const sourceLean = join(checked, 'TodoDom.lean');
const headerFile = join(out, 'source-target.json');
writeFileSync(headerFile, JSON.stringify({
  version: 1, module_name: 'TodoDom', target_key: target[0].key, pointer_bytes: target[0].value.target_pointer_size,
  lean_pointer_bits: 64, llbc_sha256: report.inputs.llbc, llbc_bytes: statSync(llbc).size,
  lean_sha256: accepted.generated, lean_bytes: statSync(sourceLean).size,
}));
const clickTargetModes = ['--source-target64', headerFile, llbc, sourceLean, ...u32MatchModes];
report.roots.click.withSourceTarget = exportRoot('click-source-target', 'click', clickTargetModes, [
  'unsupported scalar expression: Lean.Expr.app',
  '  (Lean.Expr.app',
  '    (Lean.Expr.const `Aeneas.Std.alloc.vec.Vec.len [Lean.Level.zero])',
  '    (Lean.Expr.const `TodoMvcModel.todo.Task []))',
  '  (Lean.Expr.app (Lean.Expr.const `TodoMvcModel.todo.Model.tasks []) (Lean.Expr.bvar 3))',
].join('\n'));
const clickVectorModes = clickTargetModes.toSpliced(clickTargetModes.indexOf('--private-enum-result'), 0, '--private-vector-length');
report.roots.click.withVectorLength = exportRoot('click-vector-length', 'click', clickVectorModes,
  'expected monomorphic direct functional call: Aeneas.Std.alloc.vec.Vec.index');
report.roots.click.withVectorIndex = exportRoot('click-vector-index', 'click', [...clickVectorModes, '--private-vector-index'],
  'expected monomorphic direct functional call: TodoMvcModel.alloc.vec.Vec.remove');

report.roots.unmount.withSourceTarget = exportRoot('unmount-target', 'unmount', [
  '--source-target64', headerFile, llbc, sourceLean, ...privateModes.slice(2), privateOption,
], [
  'unsupported scalar expression: Lean.Expr.app',
  '  (Lean.Expr.app',
  '    (Lean.Expr.const `Aeneas.Std.alloc.vec.Vec.len [Lean.Level.zero])',
  '    (Lean.Expr.const `TodoMvcModel.js_dom.Listener []))',
  '  (Lean.Expr.app (Lean.Expr.const `TodoMvcModel.App.listeners []) (Lean.Expr.bvar 0))',
].join('\n'));
report.roots.unmount.withVectorLength = exportRoot('unmount-vector-length', 'unmount', [
  '--source-target64', headerFile, llbc, sourceLean, ...privateModes.slice(2), privateOption, '--private-vector-length',
], 'expected monomorphic direct functional call: TodoMvcModel.alloc.vec.Vec.remove');
const opaque = 'source has no unfolding theorem';
report.hostControls = {
  read: exportRoot('storage-read', 'dom_read_json', ['--borrowed-text'], opaque),
  closest: exportRoot('dom-closest', 'js_dom.dom_closest', ['--borrowed-text'], opaque),
  stringView: exportRoot('string-as-str', 'alloc.string.String.as_str', ['--borrowed-text'], opaque),
  remove: exportRoot('listener-remove', 'js_dom.Listener.remove', [], opaque),
  vectorRemove: exportRoot('vector-remove', 'alloc.vec.Vec.remove', [], 'polymorphic source declaration'),
};
report.foreignSource = exportRoot('wrong-module', 'todo.new_model', [],
  'callee is outside selected source module: TodoMvcModel.todo.new_model', 'AeneasScalar');

const [document, certificate] = exportRoot('model', 'todo.new_model', []);
const bytes = read(document);
const proof = read(certificate);
const parsed = JSON.parse(bytes);
assert.deepEqual(parsed.functions.map(fn => fn.name), ['TodoMvcModel.todo.new_model']);
requireEnumCompletion(runLean('model-proof', certificate), proof, parsed, 'full-module constructor');
const literal = parsed.functions[0].body[1][2][1];
assert.deepEqual(literal, ['literal', 1]);
literal[1] = 2;
try {
  writeFileSync(document, JSON.stringify(parsed));
  const rejection = requireKernelFalseClaim(runLean('stale-bytes', certificate), 'stale constructor bytes');
  assert.match(rejection, /json_matches' depends on axioms: \[[^\]]*\bsorryAx\b/);
  assert.match(rejection, /source_eq0' depends on axioms: \[propext, Classical.choice, Quot.sound\]/);
} finally {
  writeFileSync(document, bytes);
}
report.constructor = { document: sha(document), certificate: sha(certificate) };

const coreProof = join(out, 'CoreOptionalU32.lean');
writeFileSync(coreProof, read(coreOption));
requireProcessSuccess(runLean('checked-core-option', coreProof, ['-o', join(out, 'CoreOptionalU32.olean')]), 'existing Core option proof');
const editing = join(out, 'AeneasTodoEditingOption.lean');
writeFileSync(editing, read(join(root, 'tools/fixtures/AeneasTodoEditingOption.lean')));
const editingResult = runLean('editing-option', editing);
const ledger = "'AeneasTodoEditingOption.";
const claims = ['optional_u32_match_preserves_payload', 'fromCore_toCore', 'toCore_fromCore', 'decode_editing',
  'exported_editing_uses_core_option', 'wrong_functional_value_refused',
  'none_is_null', 'zero_is_present', 'maximum_is_exact', 'wrong_field_refused', 'extra_field_refused'];
requireLeanSuccess(editingResult, 'actual App.editing codec', ledger + claims.at(-1) + "' ");
assert(editingResult.stdout.includes('Found the original Option U32 matcher in TodoMVC change'));
const printed = editingResult.stdout.split('\n').filter(line => line.startsWith(ledger));
assert.deepEqual(printed.map(line => line.slice(ledger.length).split("' ")[0]), claims);
for (const line of printed) {
  const axioms = /depends on axioms: \[([^\]]*)\]$/.exec(line);
  if (axioms) assert(axioms[1].split(',').every(name => ['propext', 'Classical.choice', 'Quot.sound'].includes(name.trim())));
}
report.editingProof = sha(editing);
if (coreLength) {
  const coreSource = join(out, 'CoreVectorLength.lean');
  writeFileSync(coreSource, read(coreLength));
  requireProcessSuccess(runLean('core-vector-length', coreSource,
    ['-o', join(out, 'CoreVectorLength.olean')]), 'existing Core vector length proof');
  const listener = join(out, 'AeneasTodoListenerLength.lean');
  writeFileSync(listener, read(join(root, 'tools/fixtures/AeneasTodoListenerLength.lean')));
  const listenerResult = runLean('listener-length', listener);
  requireLeanSuccess(listenerResult, 'actual listener length', "'todo_listener_length_matches_lowered_operation' ");
  assert.match(listenerResult.stdout, /^'todo_listener_length_fits_source' /m);
  assert.match(listenerResult.stdout, /^'todo_listener_length_matches_core' /m);
  const unmountAxioms = /^'TodoMvcModel\.unmount' depends on axioms: \[([^\]]+)\]/m.exec(listenerResult.stdout)?.[1];
  assert(unmountAxioms, 'retained unmount axiom ledger is required');
  const expectedDependencies = ['TodoMvcModel.alloc.vec.Vec.remove', 'TodoMvcModel.js_dom.dom_unlisten'];
  for (const dependency of expectedDependencies)
    assert(unmountAxioms.split(',').map(name => name.trim()).includes(dependency));
  report.unmountDependencies = expectedDependencies;
  report.listenerLength = { source: sha(listener), coreModel: sha(coreLength) };
}
if (coreOptionalRecord) {
  const shared = join(out, 'CoreOptionalRecord.lean');
  writeFileSync(shared, read(coreOptionalRecord));
  requireProcessSuccess(runLean('core-optional-record', shared, ['-o', join(out, 'CoreOptionalRecord.olean')]),
    'existing Core optional record proof');
  const source = join(out, 'OptionalElement.lean');
  writeFileSync(source, read(join(root, 'tools/fixtures/AeneasTodoOptionalElement.lean')));
  const proof = runLean('optional-element', source);
  const claims = ['optional_element_encoding', 'zero_is_absent', 'maximum_preserves_handle'];
  requireLeanSuccess(proof, 'actual optional_element encoding', "'TodoOptionalElementEvidence.maximum_preserves_handle' ");
  for (const name of claims)
    assert(proof.stdout.includes("'TodoOptionalElementEvidence." + name + "' "));
  report.optionalElement = { proof: sha(source), coreProof: sha(shared) };
}
if (coreVectorIndex) {
  const shared = join(out, 'CoreVectorIndex.lean');
  writeFileSync(shared, read(coreVectorIndex));
  requireProcessSuccess(runLean('core-owned-vector-index', shared, ['-o', join(out, 'CoreVectorIndex.olean')]),
    'existing Core owned-vector index proof');
  const bridge = join(out, 'OwnedVectorIndex.lean');
  writeFileSync(bridge, read(join(root, 'tools/fixtures/AeneasTodoOwnedVectorIndex.lean')));
  const proof = runLean('owned-vector-index', bridge);
  requireLeanSuccess(proof, 'actual owned Task vector index', 'Found the original owned Task vector usize index');
  assert(proof.stdout.includes('The same retained loop calls opaque Vec::remove without an unfolding theorem'));
  for (const claim of ['pinned_index_agrees_with_core', 'pinned_index_rejects_full_width', 'exported_index_agrees_with_core'])
    assert(proof.stdout.includes("'TodoOwnedVectorIndexEvidence." + claim + "' "));
  report.ownedVectorIndex = { proof: sha(bridge), coreProof: sha(shared) };
}
report.complete = true;
save();
console.log('Checked browser-root refusals, unchanged new_model, and the Core option codec for App.editing.');
