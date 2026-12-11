import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, reference, source, native, stage] = process.argv.slice(2);
assert(stage, 'expected EMITTER CORE-REFERENCE INPUT.llbc NATIVE STAGE');
const out = mkdtempSync(join(stage, 'llbc-mixed-storage-'));
const manifest = join(out, 'unit.json');
const host = join(out, 'fixture-host.mjs');
const bindings = join(out, 'bindings.json');
writeFileSync(manifest, JSON.stringify({
    roots: ['observe_and_update'],
    exports: [{name: 'observe_and_update', function: 0}],
    boundary: 'checked_rust_scalars',
}));
writeFileSync(bindings, JSON.stringify({
    imports: {open_saved: ['./fixture-host.mjs', 'open_saved']},
    host_signatures: {open_saved: [['text'], '?{value:u32}']},
}));
writeFileSync(host, `let fixture;
export function install(value) { fixture = value; }
export function open_saved(key) {
    if (key !== 'wire-and-storage') throw new Error('unexpected key');
    return fixture();
}`);
const run = (command, args) => spawnSync(command, args, {encoding: 'utf8', timeout: 30000});
const emit = (input, output) => run(emitter, [
    'llbc', input, manifest, output, '--host-bindings', bindings, '--wire-views',
]);
const output = join(out, 'unit.mjs');
requireProcessSuccess(emit(source, output), 'mixed storage emission');
assert.match(readFileSync(join(out, 'unit.d.mts'), 'utf8'),
    /export function observe_and_update\(p0: number\): number;\n$/);
const {observe_and_update} = await import(pathToFileURL(output));
const {install} = await import(pathToFileURL(host));
const cases = [
    ['none', 10, 33],
    ['0', 8, 8],
    ['12', 0, 12],
    ['4294967294', 1, 0xffffffff],
    ['4294967295', 1, 'overflow'],
];
for (const [saved, delta, expected] of cases) {
    const trace = [];
    install(() => {
        trace.push('open');
        if (saved === 'none') return null;
        return {value: {get value() { trace.push('value'); return Number(saved); }}};
    });
    if (expected === 'overflow') assert.throws(() => observe_and_update(delta), /^Error: Rust panic$/);
    else assert.equal(observe_and_update(delta), expected);
    assert.deepEqual(trace, saved === 'none' ? ['open'] : ['open', 'value']);
    for (const [runner, result] of [
        ['native', run(native, [saved, String(delta)])],
        ['Core', run(reference, [source, manifest, bindings, saved, String(delta)])],
    ]) {
        requireProcessSuccess(result, runner);
        assert.equal(result.stderr, '');
        assert.equal(result.stdout, `${expected}\n`);
    }
}
const failure = new TypeError('selected getter failure');
install(() => ({value: {get value() { throw failure; }}}));
assert.throws(() => observe_and_update(0xffffffff), error => error === failure);
install(() => null);
assert.equal(observe_and_update(1), 24);

function inventory(doc) {
    const declaration = doc.translated.fun_decls.find(f =>
        f?.item_meta.name.at(-1).Ident?.[0] === 'observe_and_update');
    const originals = declaration.body.Structured.body.statements;
    const site = originals.find(s => s.kind.Assign?.[1]?.Ref?.kind === 'TwoPhaseMut');
    assert(site, 'missing original two-phase receiver');
    const borrow = site.kind.Assign[1].Ref;
    const receiver = borrow.place.kind.Projection[0];
    const call = originals.find(s => s.kind.Call?.call.args.some(a =>
        a.Move?.kind.Local === site.kind.Assign[0].kind.Local));
    const choice = originals.find(s => s.kind.Switch);
    return {originals, site, borrow, receiver, call, choice};
}
const controls = [
    ['owner-in-prelude', 'mixed storage accepts only scalar values from the prelude',
        ({originals, receiver, choice}) => {
            originals.splice(originals.indexOf(choice), 0, {kind: {Borrowck: {FakeRead: receiver}}});
        }],
    ['forged-shared-reservation', 'projected storage borrow requires writable access',
        ({borrow}) => { borrow.kind = 'Shared'; }],
    ['kill-owner-during-reservation', 'two-phase borrow died before call',
        ({originals, call, receiver}) => {
            originals.splice(originals.indexOf(call), 0, {kind: {StorageDead: receiver.kind.Local}});
        }],
    ['wrong-call-region', 'storage call region instantiation mismatch',
        ({call}) => { call.kind.Call.call.func.Regular.generics.regions[0].Body = 1000000; }],
];
const original = JSON.parse(readFileSync(source, 'utf8'));
for (const [name, diagnostic, mutate] of controls) {
    const copy = structuredClone(original);
    mutate(inventory(copy));
    assert.notDeepEqual(copy, original);
    const input = join(out, name + '.llbc');
    const absent = join(out, name + '.mjs');
    writeFileSync(input, JSON.stringify(copy));
    const result = emit(input, absent);
    const expected = 'scalar unit refused: ' + diagnostic;
    requireLeanRejection(result, name, expected);
    assert.equal(result.stdout, '');
    assert.equal(result.stderr.trimEnd(), expected);
    assert(!existsSync(absent) && !existsSync(absent.replace(/\.mjs$/, '.d.mts')));
}
console.log(`LLBC mixed storage: ${cases.length} native/Core/Oxc rows and ${controls.length} exact source refusals`);
