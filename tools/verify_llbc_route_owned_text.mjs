import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, source, native, stage] = process.argv.slice(2);
assert(stage, 'expected EMITTER INPUT.llbc NATIVE STAGE');
const output = mkdtempSync(join(stage, 'llbc-route-owned-text-'));
const manifest = join(output, 'unit.json');
const bindings = join(output, 'bindings.json');
const host = join(output, 'fixture-host.mjs');
writeFileSync(manifest, JSON.stringify({
    roots: ['select_route'],
    exports: [{name: 'select_route', function: 0}],
    boundary: 'checked_rust_scalars',
}));
const authorization = {
    imports: {
        get_owned_text: ['./fixture-host.mjs', 'get_owned_text'],
        equal_text: ['./fixture-host.mjs', 'equal_text'],
        other_text_callback: ['./fixture-host.mjs', 'other_text_callback'],
    },
    host_signatures: {
        get_owned_text: [[], 'text'],
        equal_text: [['text', 'text'], 'bool'],
        other_text_callback: [['text', 'text'], 'bool'],
    },
};
writeFileSync(bindings, JSON.stringify(authorization));
writeFileSync(host, [
    'let fixture;',
    'export function setFixture(value) { fixture = value; }',
    'export function get_owned_text() { return fixture.read(); }',
    'export function equal_text(left, right) { return fixture.compare(left, right); }',
    'export function other_text_callback() { throw new Error("unexpected callback"); }',
].join('\n'));

function emit(input, module, authority = bindings, enabled = true) {
    return spawnSync(emitter, [
        'llbc', input, manifest, module, '--host-bindings', authority,
        ...(enabled ? ['--wire-views'] : []),
    ], {encoding: 'utf8', timeout: 30000});
}
const module = join(output, 'unit.mjs');
const repeat = join(output, 'repeat.mjs');
requireProcessSuccess(emit(source, module), 'extract-to-Oxc readonly route');
requireProcessSuccess(emit(source, repeat), 'repeat extract-to-Oxc readonly route');
const js = readFileSync(module, 'utf8');
const declaration = readFileSync(join(output, 'unit.d.mts'), 'utf8');
assert.equal(js, readFileSync(repeat, 'utf8'));
assert.equal(declaration, readFileSync(join(output, 'repeat.d.mts'), 'utf8'));
assert.equal(declaration, 'export function select_route(): number;\n');
assert.match(js, /get_owned_text/);
assert.match(js, /equal_text/);
assert.doesNotMatch(js, /other_text_callback/);

const {select_route} = await import(pathToFileURL(module));
const {setFixture} = await import(pathToFileURL(host));
const active = '#/active';
const completed = '#/completed';
const cases = [
    [active, 'none', '1', ['read', active]],
    [completed, 'none', '2', ['read', active, completed]],
    ['quoted "é😀', 'none', '0', ['read', active, completed]],
    [active, completed, '1', ['read', active]],
    ['other', 'read', 'failure', ['read']],
    ['other', active, 'failure', ['read', active]],
    ['other', completed, 'failure', ['read', active, completed]],
];
for (const [text, failAt, expected, trace] of cases) {
    const oracle = spawnSync(native, [text, failAt], {encoding: 'utf8', timeout: 30000});
    requireProcessSuccess(oracle, 'native route text');
    assert.equal(oracle.stderr, '');
    assert.equal(oracle.stdout, expected + '\n' + trace.join(',') + '\n');

    const error = new TypeError('original failure');
    const seen = [];
    setFixture({
        read() {
            seen.push('read');
            if (failAt === 'read') throw error;
            return text;
        },
        compare(left, right) {
            assert.equal(left, text);
            seen.push(right);
            if (failAt === right) throw error;
            return left === right;
        },
    });
    if (expected === 'failure') assert.throws(select_route, cause => cause === error);
    else assert.equal(select_route(), Number(expected));
    assert.deepEqual(seen, trace);
}

function refuse(label, diagnostic, input = source, authority = bindings, optIn = true) {
    const absent = join(output, label + '.mjs');
    const result = emit(input, absent, authority, optIn);
    requireLeanRejection(result, label, 'scalar unit refused: ' + diagnostic);
    assert.equal(result.stdout, '');
    assert.equal(result.stderr.trimEnd(), 'scalar unit refused: ' + diagnostic);
    assert(!existsSync(absent) && !existsSync(absent.replace(/\.mjs$/, '.d.mts')));
}
const original = JSON.parse(readFileSync(source, 'utf8'));
function named(doc, name) {
    return doc.translated.fun_decls.find(entry => entry?.item_meta.name.at(-1)?.Ident?.[0] === name);
}
function findCall(statements, callee) {
    for (const {kind} of statements) {
        if (kind.Call?.call.func.Regular.kind.Fun === callee) return kind.Call;
        for (const branch of kind.Switch?.branches ?? []) {
            const found = findCall(branch.statements, callee);
            if (found) return found;
        }
    }
    return undefined;
}
const controls = [
    ['other-callback', 'owned host text requires one original producer and one comparison identity',
        (call, doc) => { call.call.func.Regular.kind.Fun = named(doc, 'other_text').def_id; }],
    ['ordered-arguments', 'host text comparison requires the owned view followed by a promoted literal',
        call => call.call.args.reverse()],
    ['bad-region', 'host text comparison requires a scoped Boolean call',
        call => { call.call.func.Regular.generics.regions[0].Body = 9999; }],
    ['missing-silent-drop', 'missing original owned String cleanup',
        call => call.on_unwind.statements.shift()],
    ['forged-drop', 'owned String requires exact generated conditional drop glue',
        call => { call.on_unwind.statements[0].kind.Drop.fn_ptr.kind.Fun = 9999; }],
    ['bad-nested-cleanup', 'owned String nested cleanup requires the original panic-in-cleanup',
        call => { call.on_unwind.statements[0].kind.Drop.on_unwind.statements.at(-1).kind = 'Return'; }],
];
for (const [label, diagnostic, mutate] of controls) {
    const doc = structuredClone(original);
    const root = named(doc, 'select_route');
    const compare = named(doc, 'same_text').def_id;
    const call = findCall(root.body.Structured.body.statements, compare);
    assert(call, 'expected original text call');
    mutate(call, doc);
    assert.notDeepEqual(doc, original);
    const changed = join(output, label + '.llbc');
    writeFileSync(changed, JSON.stringify(doc));
    refuse(label, diagnostic, changed);
}
refuse('without-opt-in', 'scalar Core refuses call unwind effects', source, bindings, false);
const unauthorized = structuredClone(authorization);
delete unauthorized.imports.equal_text;
delete unauthorized.host_signatures.equal_text;
const reduced = join(output, 'reduced-bindings.json');
writeFileSync(reduced, JSON.stringify(unauthorized));
refuse('unauthorized-comparison', 'unauthorized host symbol', source, reduced);
console.log('LLBC hosted route: ' + cases.length + ' native/Oxc behaviors and ' +
    (controls.length + 2) + ' exact refusals');
