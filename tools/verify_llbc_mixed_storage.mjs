import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, reference, source, native, stage, root = 'observe_and_update'] = process.argv.slice(2);
assert(['observe_and_update', 'observe_owned', 'observe_release', 'observe_text_helper', 'observe_vec_append'].includes(root));
const observesText = root === 'observe_text_helper' || root === 'observe_vec_append';
const observesAppend = root === 'observe_vec_append';
const original = JSON.parse(readFileSync(source, 'utf8'));
const hasTextHost = original.translated.fun_decls.some(declaration =>
    declaration?.item_meta.is_extern && declaration.item_meta.name.at(-1)?.Ident?.[0] === 'text_word');
assert(stage, 'expected EMITTER CORE-REFERENCE INPUT.llbc NATIVE STAGE');
const out = mkdtempSync(join(stage, 'llbc-mixed-storage-'));
const manifest = join(out, 'unit.json');
const host = join(out, 'fixture-host.mjs');
const bindings = join(out, 'bindings.json');
writeFileSync(manifest, JSON.stringify({
    roots: [root],
    exports: [{name: root, function: 0}],
    boundary: 'checked_rust_scalars',
}));
const targets = {
    imports: {open_saved: ['./fixture-host.mjs', 'open_saved']},
    host_signatures: {open_saved: [['text'], '?{value:u32}']},
};
if (hasTextHost) {
    targets.imports.text_word = ['./fixture-host.mjs', 'text_word'];
    targets.host_signatures.text_word = [['text'], 'u32'];
}
writeFileSync(bindings, JSON.stringify(targets));
writeFileSync(host, `let fixture;
export function install(value) { fixture = value; }
export function open_saved(key) {
    if (key !== 'wire-and-storage') throw new Error('unexpected key');
    return fixture();
}
let text;
export function installText(target) { text = target; }
export function text_word(value) { return text(value); }
`);
const run = (command, args) => spawnSync(command, args, {encoding: 'utf8', timeout: 30000});
const emit = (input, output) => run(emitter, [
    'llbc', input, manifest, output, '--host-bindings', bindings, '--wire-views',
]);
const output = join(out, 'unit.mjs');
requireProcessSuccess(emit(source, output), 'mixed storage emission');
assert(readFileSync(join(out, 'unit.d.mts'), 'utf8').endsWith(
    `export function ${root}(p0: number): number;\n`));
const {[root]: observe_and_update} = await import(pathToFileURL(output));
const {install, installText} = await import(pathToFileURL(host));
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
    installText(value => {
        assert.equal(value, 'suffix-text');
        trace.push('text');
        return 0;
    });
    if (expected === 'overflow') assert.throws(() => observe_and_update(delta), /^Error: Rust panic$/);
    else assert.equal(observe_and_update(delta), expected);
    const expectedTrace = saved === 'none' ? ['open'] : ['open', 'value'];
    if (observesText && expected !== 'overflow') expectedTrace.push('text');
    assert.deepEqual(trace, expectedTrace);
    for (const [runner, result] of [
        ['native', run(native, [saved, String(delta), root])],
        ['Core', run(reference, [source, manifest, bindings, saved, String(delta), root])],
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
        f?.item_meta.name.at(-1).Ident?.[0] === root);
    const originals = declaration.body.Structured.body.statements;
    const site = originals.find(s => s.kind.Assign?.[1]?.Ref?.kind === 'TwoPhaseMut');
    assert(site, 'missing original two-phase receiver');
    const borrow = site.kind.Assign[1].Ref;
    const receiver = borrow.place.kind.Projection?.[0] ?? borrow.place;
    const call = originals.find(s => s.kind.Call?.call.args.some(a =>
        a.Move?.kind.Local === site.kind.Assign[0].kind.Local));
    const choice = originals.find(s => s.kind.Switch);
    return {originals, site, borrow, receiver, call, choice};
}
const controls = [
    ['owner-in-prelude', 'mixed storage requires an owned value from the prelude',
        ({originals, receiver, choice}) => {
            originals.splice(originals.indexOf(choice), 0, {kind: {Borrowck: {FakeRead: receiver}}});
        }],
    ['forged-shared-reservation', ['observe_release', 'observe_vec_append'].includes(root) ? 'borrow kind/access mismatch' : 'projected storage borrow requires writable access',
        ({borrow}) => { borrow.kind = 'Shared'; }],
    ['kill-owner-during-reservation', 'two-phase borrow died before call',
        ({originals, call, receiver}) => {
            originals.splice(originals.indexOf(call), 0, {kind: {StorageDead: receiver.kind.Local}});
        }],
    ['wrong-call-region', 'storage call region instantiation mismatch',
        ({call}) => { call.kind.Call.call.func.Regular.generics.regions[0].Body = 1000000; }],
];
if (root === 'observe_owned') {
    controls.push(
        ['retired-prelude-owner', 'mixed storage transfer requires a live owned record on each incoming path',
            ({originals, receiver}) => {
                const edge = originals.findIndex(s => s.kind.StorageLive === receiver.kind.Local);
                const carrier = originals.slice(0, edge).reverse().find(s =>
                    s.kind.Assign?.[1]?.Use?.[0]?.Move?.ty?.Untagged?.Adt);
                assert(edge > 0 && carrier);
                const incoming = carrier.kind.Assign[0].kind.Local;
                originals.splice(edge, 0, {kind: {StorageDead: incoming}});
            }],
        ['copied-instead-of-moved', 'storage plan refuses whole-record moves or copies',
            ({originals, receiver}) => {
                const edge = originals.findIndex(s => s.kind.StorageLive === receiver.kind.Local);
                const first = originals.slice(edge).find(s =>
                    s.kind.Assign?.[1]?.Use?.[0]?.Move?.ty?.Untagged?.Adt);
                const use = first.kind.Assign[1].Use;
                use[0] = {Copy: [use[0].Move, null]};
            }],
    );
}
if (root === 'observe_release' || observesAppend) {
    function ownerCleanup({call, receiver}) {
        const block = call.kind.Call.on_unwind.statements;
        const local = receiver.kind.Local;
        const drop = block.find(statement => statement.kind.Drop?.place.kind.Local === local);
        assert(drop, 'missing original owner cleanup');
        return {block, local, drop};
    }
    controls.push(
        ['unwind-renamed-glue', 'wire release requires exact generated drop instantiation', found => {
            ownerCleanup(found).drop.kind.Drop.fn_ptr.kind.Fun = 1000000;
        }],
        ['unwind-owner-storage-dead', 'storage unwind requires one live exclusive or unborrowed owner', found => {
            const {block, local, drop} = ownerCleanup(found);
            block.splice(block.indexOf(drop), 0, {kind: {StorageDead: local}});
        }],
        ['unwind-observable-effect', 'nontrivial unwind effects', found => {
            ownerCleanup(found).block.unshift({kind: 'UndefinedBehavior'});
        }],
    );
}
if (observesText) {
    const describe = docName => original.translated.fun_decls.find(f =>
        f?.item_meta.name.at(-1)?.Ident?.[0] === docName);
    const target = describe(observesAppend ? 'prepare_append' : 'load_word').def_id;
    controls.push(
        ['wrong-text-call-region', 'storage call region instantiation mismatch', ({originals}) => {
            const helper = originals.find(statement =>
                statement.kind.Call?.call.func.Regular.kind.Fun === target);
            helper.kind.Call.call.func.Regular.generics.regions[0].Body = 1000000;
        }],
        ['foreign-text-callee-abi', 'closed text callee requires exact readonly regions and an owned result', (_, copy) => {
            const helper = copy.translated.fun_decls.find(f => f?.def_id === target);
            helper.signature.abi = 'C';
        }],
        ['escaping-text-result', 'closed text callee requires exact readonly regions and an owned result', (_, copy) => {
            const helper = copy.translated.fun_decls.find(f => f?.def_id === target);
            helper.signature.output = structuredClone(helper.signature.inputs[0]);
        }],
    );
    const textFailure = new URIError('text observer failure');
    install(() => null);
    installText(() => { throw textFailure; });
    assert.throws(() => observe_and_update(1), error => error === textFailure);
}
const nominal = name => original.translated.type_decls.find(
    type => type?.item_meta.name.at(-1)?.Ident?.[0] === name,
)?.def_id;
const constructor = (statements, id) => statements.find(statement =>
    statement.kind.Assign?.[1]?.Aggregate?.[0]?.Adt?.[0].id === id &&
    statement.kind.Assign[1].Aggregate[0].Adt[1] !== null);
const declarations = readFileSync(join(out, 'unit.d.mts'), 'utf8');
const option = nominal('Option');
if (option !== undefined && constructor(inventory(original).originals, option)) {
    assert.match(declarations, /"editing": null \| \{ value: number \}/);
    controls.push(['wrong-editing-tag', 'storage optional constructor variant or payload mismatch',
        ({originals}) => {
            constructor(originals, option).kind.Assign[1].Aggregate[0].Adt[1] = 1000000;
        }]);
}
const mode = nominal('Mode');
if (mode !== undefined && constructor(inventory(original).originals, mode)) {
    assert.match(declarations, /"mode": 0 \| 7/);
    controls.push(['wrong-mode-tag', 'unknown fieldless enum variant',
        ({originals}) => {
            constructor(originals, mode).kind.Assign[1].Aggregate[0].Adt[1] = 1000000;
        }]);
}
for (const [name, diagnostic, mutate] of controls) {
    const copy = structuredClone(original);
    mutate(inventory(copy), copy);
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
