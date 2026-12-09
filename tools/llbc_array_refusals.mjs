// Negative admission evidence against each freshly extracted cohort and the
// actual emitted CLI. These are labelled mutations, not additional Rust sources.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
const clone = value => structuredClone(value);
function selected(source) {
  const declarations = source.translated.fun_decls.filter(Boolean);
  const root = declarations.find(d => d.item_meta.is_local &&
    d.item_meta.name.at(-1)?.Ident?.[0] === 'byte_at');
  assert(root, 'fresh byte_at fixture declaration');
  const statements = root.body.Structured.body.statements;
  const aggregate = statements.find(s => s.kind?.Assign?.[1]?.Aggregate);
  const borrow = statements.find(s => s.kind?.Assign?.[1]?.Ref?.kind === 'Shared');
  assert(aggregate && borrow, 'actual aggregate and shared borrow');
  const borrowId = borrow.kind.Assign[0].kind.Local;
  const callIndex = statements.findIndex(s => s.kind?.Call?.call?.args?.[0]?.Move?.kind?.Local === borrowId);
  assert(callIndex >= 0, 'actual standard array index call');
  const call = statements[callIndex].kind.Call;
  const readIndex = statements.findIndex((s,n) => n > callIndex && s.kind?.Assign);
  assert(readIndex >= 0, 'actual immediate scalar dereference');
  const callee = declarations.find(d => d.def_id === call.call.func.Regular.kind.Fun);
  assert(callee?.src?.TraitImpl, 'actual trait-implementation callee');
  const implId = callee.src.TraitImpl.impl_ref.id;
  const implementation = source.translated.trait_impls.find(d => d?.def_id === implId);
  assert(implementation, 'actual standard implementation metadata');
  return {root, statements, aggregate, borrow, borrowId, call, callIndex, readIndex, callee, implementation};
}
export function checkArrayRefusals({emitter, extracted, manifest, outputDir, label}) {
  // Establish assumptions before creating any mutation. A changed extraction
  // schema fails the harness rather than silently reducing refusal coverage.
  selected(extracted);
  const mutations = [
    ['array-length-type', ({aggregate}) => {
      aggregate.kind.Assign[1].Aggregate[0].Array[1].Untagged.ty.Untagged.Scalar.Integer.Unsigned = 'U32';
    }],
    ['array-tail', ({aggregate}) => { aggregate.kind.Assign[1].Aggregate[0].Array[2] = true; }],
    ['array-count', ({aggregate}) => { aggregate.kind.Assign[1].Aggregate[1].pop(); }],
    ['array-nonliteral-length', ({aggregate}) => {
      aggregate.kind.Assign[1].Aggregate[0].Array[1].Untagged.kind = {Var: {Free: 0}};
    }],
    ['index-trait-witness', ({call}) => { call.call.func.Regular.generics.trait_refs = []; }],
    ['callee-local-spoof', ({callee}) => { callee.item_meta.is_local = true; }],
    ['method-implementation-link', ({implementation}) => { implementation.methods[0].skip_binder.id = 999999; }],
    ['duplicate-trait-identity', (site, source) => {
      const trait = source.translated.trait_decls.find(d => d?.item_meta?.lang_item === 'Index');
      assert(trait, 'actual Index lang item');
      const duplicate = clone(trait);
      duplicate.item_meta.name = [{Ident: ['unrelated', 0]}];
      duplicate.item_meta.lang_item = null;
      source.translated.trait_decls.push(duplicate);
    }],
    ['index-unwind-effects', ({call, borrow}) => {
      call.on_unwind.statements = [
        {kind: {StorageDead: borrow.kind.Assign[1].Ref.place.kind.Local}},
        {kind: 'UndefinedBehavior'},
      ];
    }],
    ['mutable-borrow', ({borrow}) => { borrow.kind.Assign[1].Ref.kind = 'Mut'; }],
    ['borrow-metadata', ({borrow}) => { borrow.kind.Assign[1].Ref.ptr_metadata = null; }],
    ['read-reference-killed', ({statements, call, readIndex}) => {
      statements.splice(readIndex, 0, {kind: {StorageDead: call.dest.kind.Local}});
    }],
    ['reference-reuse', ({statements, borrow, callIndex, readIndex}) => {
      const repeat = [clone(borrow), clone(statements[callIndex]), clone(statements[readIndex])];
      statements.splice(readIndex + 1, 0, ...repeat);
    }],
    ['missing-dereference', ({statements, readIndex}) => { statements.splice(readIndex, 1); }],
    ['dead-unknown-local', ({statements}) => { statements.push({kind: {StorageDead: 999999}}); }],
    ['dead-unsupported-remainder', ({statements, readIndex}) => {
      const dead = clone(statements[readIndex]);
      const scalar = {Untagged: {Scalar: {Integer: {Unsigned: 'U8'}}}};
      const constant = text => ({Const: {Untagged: {kind: {Integer: {Unsigned: ['U8', text]}}, ty: scalar}}});
      dead.kind.Assign[1] = {BinaryOp: [{Rem: null}, constant('7'), constant('3')]};
      statements.push(dead);
    }],
    ['public-array-parameter', ({root, aggregate}) => {
      root.signature.inputs[0] = clone(aggregate.kind.Assign[0].ty);
    }],
    ['unsafe-array-root', ({root}) => { root.signature.is_unsafe = true; }],
    ['foreign-array-root', ({root}) => { root.signature.abi = 'C'; }],
    ['missing-root-abi', ({root}) => { delete root.signature.abi; }],
  ];
  const directory = path.join(outputDir, label + '-refusals');
  fs.mkdirSync(directory);
  const results = [];
  for (const [name, mutate] of mutations) {
    const source = clone(extracted);
    mutate(selected(source), source);
    const input = path.join(directory, name + '.llbc');
    const output = path.join(directory, name + '.mjs');
    const declaration = output.replace(/\.mjs$/, '.d.mts');
    fs.writeFileSync(input, JSON.stringify(source));
    assert(!fs.existsSync(output) && !fs.existsSync(declaration));
    const command = [emitter, 'llbc', input, manifest, output];
    const result = spawnSync(command[0], command.slice(1), {encoding: 'utf8', maxBuffer: 8 * 1024 * 1024});
    fs.writeFileSync(path.join(directory, name + '.stdout'), result.stdout || '');
    fs.writeFileSync(path.join(directory, name + '.stderr'), result.stderr || '');
    const outcome = {name, command, status: result.status, signal: result.signal,
      error: result.error ? String(result.error) : null,
      inputHash: createHash('sha256').update(fs.readFileSync(input)).digest('hex')};
    fs.writeFileSync(path.join(directory, name + '.json'), JSON.stringify(outcome, null, 2) + '\n');
    assert.equal(result.error, undefined, name + ': process/resource failure');
    assert.equal(result.signal, null, name + ': signal is not admission refusal');
    assert.equal(result.status, 1, name + ': exact compiler refusal exit');
    assert.match(result.stderr, /^scalar unit refused:/m, name + ': normal compiler error path');
    assert(!/out of memory|memory allocation|resource temporarily unavailable|stack overflow|panicked at|internal compiler error/i.test(result.stderr), name + ': resource/internal failure');
    assert(!fs.existsSync(output), name + ': no module output');
    assert(!fs.existsSync(declaration), name + ': no declaration output');
    results.push(outcome);
  }
  fs.writeFileSync(path.join(directory, 'report.json'), JSON.stringify({label, kind: 'negative mutations of fresh extraction, actual emitted CLI', results}, null, 2) + '\n');
  return {count: results.length, directory, exactExit: 1, noSignals: true, noOutputs: true};
}
