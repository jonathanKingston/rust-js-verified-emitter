// Ordinary LLBC public invocations and the independent Core interpreter.
// Run after tools/build.sh so production's Lean-generated helper is available.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {copyFileSync, existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [bin, charon, dist, tsc, stage] = process.argv.slice(2);
const dir = mkdtempSync(join(stage, 'local-arrays-'));
const path = name => join(dir, name);
function save(name, text) {
    writeFileSync(path(name), text, {flag: 'wx'});
    return path(name);
}
const cli = join(bin, 'llbc-emit-js');
const run = (cmd, args, input) => spawnSync(cmd, args, {input, encoding: 'utf8', timeout: 60000});
function checked(cmd, args, input) {
    const result = run(cmd, args, input);
    requireProcessSuccess(result, cmd);
    return result.stdout;
}
const sha = file => createHash('sha256').update(readFileSync(file)).digest('hex');
const source = 'tools/llbc_local_arrays.rs';
assert.equal(sha(source), '61b396905111e41181de5734234a7bade87d263ff2af02dade3c7f1c480b5247');
copyFileSync(join(dist, 'scalar.mjs'), path('scalar.mjs'));
const limits = [0, 1, 2, 3, 4, 255, 65536, 0x80000000, 0xfffffffe, 0xffffffff];
const cases = {
    lookup: limits.map(i => [i]),
    offset: limits.map(i => [i]),
    reverse: limits.map(i => [i]),
    constant: [[]],
    from_argument: limits.map(i => [i, 0xffffffff]),
    from_arguments: limits.map(i => [0, 0x80000000, 0xffffffff, i]),
    choose: limits.flatMap(i => [[i, false], [i, true]]),
    plus: limits.flatMap(i => [[i, 1], [i, 0xffffffff]]),
    sum: limits.flatMap(i => limits.map(j => [i, j])),
    pair: limits.map(i => [i]),
};
const roots = Object.keys(cases);
const bindings = save('bindings.json', '{}\n');
const spec = save('unit.json', JSON.stringify({
    roots, exports: roots.map((name, id) => ({name, function: id})), boundary: 'checked_rust_scalars',
}));
const rows = roots.flatMap((name, id) => cases[name].map(args => ({name, id, args})));
const rust = save('native.rs', [
    '#[path=' + JSON.stringify(resolve(source)) + '] mod fixture;',
    'fn main() {',
    '    std::panic::set_hook(Box::new(|_| {}));',
    ...rows.map(({name, args}) =>
        `    match std::panic::catch_unwind(|| fixture::${name}(${args.join(',')})) {
            Ok(value) => println!("{value}"), Err(_) => println!("panic"),
        }`),
    '}',
].join('\n'));
checked('rustc', ['--edition=2024', '-C', 'overflow-checks=on', rust, '-o', path('native')]);
const expected = checked(path('native'), []).trim().split('\n');
assert.equal(expected.length, rows.length);
const requests = rows.map(({id, args}) => [id, ...args].join(' ')).join('\n') + '\n';
const outcomes = {offset: 'Overflow', reverse: 'Underflow', lookup: 'IndexOutOfBounds',
    plus: 'IndexOutOfBounds', pair: 'IndexOutOfBounds'};
const consumers = [];
for (const width of [32, 64]) {
    const input = path(width + '.llbc');
    checked(charon, ['rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
        '--dest-file=' + input, '--', '--crate-type=lib', '--edition=2024', '-C', 'overflow-checks=on',
        '--out-dir', dir, ...(width === 32 ? ['--target=wasm32-unknown-unknown'] : []), source]);
    const document = JSON.parse(readFileSync(input)).translated;
    assert.equal(document.target_information[0].value.target_pointer_size, width / 8);
    const legacy = path('old' + width + '.mjs');
    checked(cli, [input, legacy, bindings]);
    // Independently built 3769bd9cf01e5d05ab036a0cef144ded7c1ea92b on both inputs.
    assert.equal(sha(legacy), '71f824abf30865159e3cc49efda0316ba4b6865830baac9f46a88c99fc84d0ce');
    assert.equal(sha(path('old' + width + '.d.mts')), '4cf2c92d9f201a47a659179bf4311966c8e564dcde96421033ccab28338d8b14');
    const output = path('shared' + width + '.mjs');
    for (const prefix of ['shared', 'repeat']) {
        checked(cli, ['--shared', input, path(prefix + width + '.mjs'), bindings, '--canonical-output']);
    }
    for (const suffix of ['.mjs', '.d.mts']) {
        assert.deepEqual(readFileSync(path('shared' + width + suffix)), readFileSync(path('repeat' + width + suffix)));
    }
    const check = join(bin, 'scalar-unit-check');
    const args = ['llbc', input, spec];
    assert.deepEqual(checked(check, args, requests).trim().split('\n'), expected);
    const detail = checked(check, ['--trap-kind', ...args], requests).trim().split('\n');
    assert.equal(detail.length, rows.length);
    for (const [name, kind] of Object.entries(outcomes)) {
        const index = rows.findIndex(row => row.name === name && row.args[0] === 0xffffffff);
        assert.equal(detail[index], 'trap:' + kind, name);
    }
    assert.equal(detail[rows.findIndex(row => row.name === 'plus' && row.args[0] === 0 &&
        row.args[1] === 0xffffffff)], 'trap:Overflow');
    for (const artifact of [legacy, output]) {
        const module = await import(pathToFileURL(artifact));
        assert.deepEqual(Object.keys(module), roots.toSorted());
        rows.forEach(({name, args}, i) => {
            if (expected[i] === 'panic') {
                assert.throws(() => module[name](...args), e => e.constructor === Error && e.message === 'Rust panic');
            } else {
                assert.equal(module[name](...args), Number(expected[i]));
            }
        });
        assert(Object.is(module.from_argument(0, -0), -0));
        assert.equal(module.lookup(-0), 3);
        let coerced = 0;
        for (const bad of [-1, 0.5, NaN, Infinity, 2 ** 32, 0n, true, null, undefined, '1',
            {valueOf() { coerced++; return 1; }}]) {
            assert.throws(() => module.choose(bad, false), RangeError);
            assert.throws(() => module.sum(3, bad), RangeError);
        }
        assert.equal(coerced, 0);
        assert.throws(() => module.choose(3, 0), TypeError);
    }
    consumers.push(`import * as a${width} from './old${width}.mjs';
import * as b${width} from './shared${width}.mjs';
const before${width}: typeof a${width} = b${width};
const after${width}: typeof b${width} = a${width};`);
}
checked(process.execPath, [tsc, '--strict', '--noEmit', '--module', 'NodeNext', save('consumer.mts', consumers.join('\n'))]);

const bind = 'local array requires a unique immutable checked u32 binding';
const read = 'local array requires a standard immediate shared index and copy';
const closed = 'local array or loan escapes its checked uses';
const mutations = [
    ['absent-live', bind, ({body}) => { body.splice(1, 1); }],
    ['extent', bind, ({array}) => { array[0].Array[1].Untagged.kind.Integer.Unsigned[1] = '2'; }],
    ['literal', bind, ({array}) => { array[1][0].Const.Untagged.kind.Integer.Unsigned[1] = '03'; }],
    ['binding-fake-read', bind, ({steps}) => { steps[3].Borrowck.FakeRead.kind.Local = 1; }],
    ['wrong-index', read, ({call}) => { call.call.args[1].Copy[0].kind.Local = 1; }],
    ['wrong-receiver', read, ({call}) => { call.call.args[0].Move.kind.Local = 2; }],
    ['wrong-identity', read, ({call}) => { call.call.func.Regular.kind.Fun += 1; }],
    ['wrong-proof', read, ({call}) => { call.call.func.Regular.generics.trait_refs[0].skip_binder.Untagged.kind.TraitImpl.id += 1; }],
    ['unwind', read, ({call}) => { call.on_unwind.statements[0].kind = 'UnwindResume'; }],
    ['wrong-deref', read, ({deref}) => { deref.kind.Projection[0].kind.Local = 5; }],
    ['writable', read, ({steps}) => { steps[11].Assign[1].Ref.kind = 'Mut'; }],
    ['duplicate-id', read, ({body}) => { body[1].id = body[0].id; }],
    ['second-use', closed, ({body, deref}) => {
        body.splice(-1, 0, {id: 90001, kind: {Borrowck: {FakeRead: deref}}});
    }],
    ['leaked-receiver', closed, ({body, call}) => {
        body.splice(-1, 0, {id: 90000, kind: {Borrowck: {FakeRead: call.call.args[0].Move}}});
    }],
    ['stale-element', bind, ({doc}) => {
        const row = doc.translated.fun_decls.find(f => f?.item_meta.name.at(-1)?.Ident?.[0] === 'from_argument');
        row.body.Structured.body.statements[5].kind.StorageDead = 2;
    }],
    ['premature-end', closed, ({body}) => {
        body.splice(4, 0, {id: 90000, kind: {StorageDead: 2}});
    }],
];
for (const [label, error, change] of mutations) {
    const doc = JSON.parse(readFileSync(path('64.llbc')));
    const root = doc.translated.fun_decls.find(f => f?.item_meta.name.at(-1)?.Ident?.[0] === 'lookup');
    const body = root.body.Structured.body.statements;
    const steps = body.map(row => row.kind);
    change({doc, body, steps, array: steps[2].Assign[1].Aggregate, call: steps[13].Call,
        deref: steps[14].Assign[1].Use[0].Copy[0]});
    const input = save(label + '.llbc', JSON.stringify(doc));
    const output = path(label + '.mjs');
    const result = run(cli, ['--shared', input, output, bindings, '--canonical-output']);
    const diagnostic = 'LLBC emission failed: ' + error + '\n';
    requireLeanRejection(result, label, diagnostic);
    assert.equal(result.stderr, diagnostic);
    assert.equal(result.stdout, '');
    assert(!existsSync(output) && !existsSync(path(label + '.d.mts')));
}
console.log('Local fixed arrays:', rows.length, 'native/production/Core/shared observations per width, exact failure order, strict TS,', mutations.length, 'LLBC refusals');
