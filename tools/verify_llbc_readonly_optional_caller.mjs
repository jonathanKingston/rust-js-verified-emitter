import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, source, stage, tsc] = process.argv.slice(2);
assert(tsc, 'expected EMITTER INPUT.llbc STAGE TSC');
const out = mkdtempSync(join(stage, 'readonly-optional-caller-'));
const artifact = name => join(out, name);
writeFileSync(artifact('manifest.json'), JSON.stringify({
    roots: ['observe'],
    exports: [{name: 'observe', function: 0}],
    boundary: 'checked_rust_scalars',
}));
writeFileSync(artifact('bindings.json'), JSON.stringify({
    imports: {open_input: ['./host.mjs', 'open_input'], lookup: ['./host.mjs', 'lookup']},
    host_signatures: {open_input: [['text'], '?{first:u32}'], lookup: [['u32'], 'u32']},
}));
writeFileSync(artifact('host.mjs'), [
    'let active;',
    'export function install(callback) { active = callback; }',
    'export function open_input(key) { return active.open(key); }',
    'export function lookup(input) { return active.lookup(input); }',
].join('\n'));

function emit(name, input = source) {
    return spawnSync(emitter, ['llbc', input, artifact('manifest.json'), artifact(name + '.mjs'),
        '--host-bindings', artifact('bindings.json'), '--wire-views'],
    {encoding: 'utf8', timeout: 30000});
}

requireProcessSuccess(emit('output'), 'checked readonly optional caller');
requireProcessSuccess(emit('repeat'), 'repeat checked readonly optional caller');
for (const ext of ['.mjs', '.d.mts']) {
    assert.deepEqual(readFileSync(artifact('output' + ext)), readFileSync(artifact('repeat' + ext)));
}
writeFileSync(artifact('consumer.mts'),
    "import {observe} from './output.mjs';\nconst result: number = observe();\nvoid result;\n");
requireProcessSuccess(spawnSync(process.execPath, [tsc, '--strict', '--noEmit',
    '--target', 'es2024', '--module', 'NodeNext', artifact('consumer.mts')],
{encoding: 'utf8', timeout: 30000}), 'readonly optional caller declaration');

const {observe} = await import(pathToFileURL(artifact('output.mjs')));
const {install} = await import(pathToFileURL(artifact('host.mjs')));
for (const [input, result] of [[null, 0], [42, 17], [0, 0xffffffff], [0xffffffff, null]]) {
    const trace = [];
    const failure = new TypeError('original lookup failure');
    const expected = input ?? 71;
    install({
        open(key) {
            trace.push(['open', key]);
            return input === null ? null : {value: {first: input}};
        },
        lookup(handle) {
            trace.push(['lookup', handle]);
            if (result === null) throw failure;
            return result;
        },
    });
    if (result === null) assert.throws(observe, error => error === failure);
    else assert.equal(observe(), expected);
    assert.deepEqual(trace, [['open', 'fixture'], ['lookup', expected]]);
}

const changed = JSON.parse(readFileSync(source, 'utf8'));
const caller = changed.translated.fun_decls.find(decl => decl?.item_meta.name.at(-1)?.Ident?.[0] === 'inspect');
const call = caller.body.Structured.body.statements.find(statement => statement.kind.Call).kind.Call;
assert.equal(call.call.func.Regular.generics.regions.length, 1);
call.call.func.Regular.generics.regions[0].Body = 0xffffffff;
writeFileSync(artifact('wrong-region.llbc'), JSON.stringify(changed));
requireLeanRejection(emit('wrong-region', artifact('wrong-region.llbc')),
    'forged readonly receiver activation', 'storage call region instantiation mismatch');
assert(!existsSync(artifact('wrong-region.mjs')) && !existsSync(artifact('wrong-region.d.mts')));
console.log('LLBC optional caller: four generated outcomes, exact repeat bytes and paired region refusal');
