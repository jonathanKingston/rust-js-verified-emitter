import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, reference, source, native, stage] = process.argv.slice(2);
assert(stage, 'expected EMITTER REFERENCE INPUT.llbc NATIVE STAGE');
const out = mkdtempSync(join(stage, 'llbc-readonly-option-'));
const bindings = join(out, 'bindings.json');
const manifest = join(out, 'unit.json');
const host = join(out, 'fixture-host.mjs');
const input = JSON.parse(readFileSync(source, 'utf8'));
writeFileSync(bindings, JSON.stringify({
    imports: Object.fromEntries(['open_saved', 'text_word', 'read_host'].map(
        name => [name, ['./fixture-host.mjs', name]],
    )),
    host_signatures: {
        open_saved: [['text'], '?{value:u32}'],
        text_word: [['text'], 'u32'],
        read_host: [['u32', 'text', 'u32'], 'u32'],
    },
}));
writeFileSync(host, "let value;\nexport function install(input) {value = input;}\n"
    + "export function open_saved(key) {\n"
    + "  if (key !== 'wire-and-storage') throw new Error('unexpected key');\n"
    + "  return value;\n}\n"
    + "export function text_word() { throw new Error('unexpected text_word'); }\n"
    + "export function read_host() { throw new Error('unexpected read_host'); }\n");
const {install} = await import(pathToFileURL(host));

function run(bin, args) {
    return spawnSync(bin, args, {encoding: 'utf8', timeout: 30000});
}

function emit(inputPath, base) {
    return run(emitter, ['llbc', inputPath, manifest, join(out, base + '.mjs'),
        '--host-bindings', bindings, '--wire-views']);
}

function setRoot(root) {
    writeFileSync(manifest, JSON.stringify({
        roots: [root], exports: [{name: root, function: 0}], boundary: 'checked_rust_scalars',
    }));
}

const rows = [
    ['none', 0, 1], ['none', 2, 0], ['0', 0, 0],
    ['1', 0, 1], ['5', 4, 1], ['5', 5, 0], ['5', 0xffffffff, 0],
];
for (const root of ['observe_optional_editing', 'observe_empty_editing']) {
    setRoot(root);
    const declaration = 'export function ' + root + '(p0: number): number;\n';
    requireProcessSuccess(emit(source, root), root);
    requireProcessSuccess(emit(source, root + '-repeat'), root + ' reproducibility');
    assert(readFileSync(join(out, root + '.d.mts'), 'utf8').endsWith(declaration));
    for (const suffix of ['.mjs', '.d.mts']) {
        assert.deepEqual(readFileSync(join(out, root + suffix)),
            readFileSync(join(out, root + '-repeat' + suffix)));
    }
    const {[root]: call} = await import(pathToFileURL(join(out, root + '.mjs')));
    for (const [saved, editing, count] of rows) {
        const expected = root === 'observe_empty_editing' ? 0 : count;
        const nativeValue = run(native, [saved, String(editing), root]);
        requireProcessSuccess(nativeValue, root + ' native');
        const coreValue = run(reference, [source, manifest, bindings, saved, String(editing), root]);
        requireProcessSuccess(coreValue, root + ' Core');
        const trace = [];
        install(saved === 'none' ? null : {value: {
            get value() {
                trace.push('value');
                return Number(saved);
            },
        }});
        assert.equal(call(editing), expected, [root, saved, editing].join(" "));
        assert.equal(Number(nativeValue.stdout.trim()), expected);
        assert.equal(Number(coreValue.stdout.trim()), expected);
        assert.deepEqual(trace, saved === 'none' ? [] : ['value']);
    }
}

function bodyOf(module, name) {
    const decl = module.translated.fun_decls.find(entry =>
        entry?.item_meta.name.at(-1)?.Ident?.[0] === name);
    assert(decl, name);
    return decl.body.Structured;
}

function statements(block) {
    return block.statements.flatMap(statement => [
        statement,
        ...(statement.kind.Loop ? statements(statement.kind.Loop) : []),
        ...(statement.kind.Switch?.branches.flatMap(statements) ?? []),
    ]);
}

function calleeOptionMention(module) {
    const body = bodyOf(module, 'count_editor_hits');
    const statement = statements(body.body).find(x => x.kind.PlaceMention?.kind.Projection
        ? x.kind.PlaceMention.kind.Projection[0].kind.Local === 2 : false);
    assert(statement);
    return statement;
}

const controls = [
    ['escaping-option', 'readonly option callee loan has an unsupported or escaping use', module => {
        const marker = calleeOptionMention(module);
        marker.kind = {Borrowck: {FakeRead: marker.kind.PlaceMention}};
    }],
    ['unwitnessed-marker', 'scalar Core refuses statement/effect', module => {
        const marker = calleeOptionMention(module);
        const body = bodyOf(module, 'count_editor_hits');
        const local = body.locals.locals.find(local => local.name === 'row');
        marker.kind.PlaceMention = {kind: {Local: local.index}, ty: local.ty};
    }],
    ['preserve-storage-readonly', 'storage plan refuses drop/loop or unsupported effect', module => {
        const body = bodyOf(module, 'count_editor_hits');
        const loop = body.body.statements.find(statement => statement.kind.Loop).kind.Loop;
        const fieldRead = statements(loop).find(statement => {
            const place = statement.kind.Assign?.[1]?.Use?.[0]?.Copy?.[0];
            return place?.kind.Projection?.[0]?.kind.Projection?.[0]?.kind.Local === 1;
        }).kind.Assign;
        fieldRead[0] = structuredClone(fieldRead[1].Use[0].Copy[0]);
    }],
];
setRoot('observe_optional_editing');
for (const [name, diagnostic, mutate] of controls) {
    const module = structuredClone(input);
    mutate(module);
    const path = join(out, name + '.llbc');
    writeFileSync(path, JSON.stringify(module));
    requireLeanRejection(emit(path, name), name, diagnostic);
    assert(!existsSync(join(out, name + '.mjs')));
    assert(!existsSync(join(out, name + '.d.mts')));
}
console.log('LLBC readonly Option: 14 native/Core/Oxc comparisons, repeat bytes and 3 exact paired refusals');
