import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireLeanRejection, requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, fixture, native, stage] = process.argv.slice(2);
assert(stage, 'expected EMITTER FIXTURE_BASE NATIVE STAGE');
const out = mkdtempSync(join(stage, 'fresh-host-record-'));
const manifest = join(out, 'manifest.json');
const bindings = join(out, 'bindings.json');
const host = join(out, 'fixture-host.mjs');
writeFileSync(manifest, JSON.stringify({
    roots: ['save_fresh'], exports: [{name: 'save_fresh', function: 0}], boundary: 'checked_rust_scalars',
}));
writeFileSync(bindings, JSON.stringify({
    imports: {persist: ['./fixture-host.mjs', 'persist']},
    host_signatures: {persist: [['text', '{version:u32,next_id:u32,tasks:[{id:u32,completed:bool,title:text}]}'], 'unit']},
}));
writeFileSync(host, [
    'let active;',
    'export function install(callback) { active = callback; }',
    'export function persist(key, record) { return active(key, record); }',
].join('\n'));

function emit(source, name, wire = true) {
    const output = join(out, name + '.mjs');
    return spawnSync(emitter, ['llbc', source, manifest, output, '--host-bindings', bindings,
        ...(wire ? ['--wire-views'] : [])], {encoding: 'utf8', timeout: 30000});
}

requireProcessSuccess(spawnSync(native, [], {encoding: 'utf8', timeout: 30000}), 'native snapshot');
requireProcessSuccess(emit(fixture + '.llbc', 'unit'), 'fresh snapshot emission');
requireProcessSuccess(emit(fixture + '.llbc', 'repeat'), 'fresh snapshot repeat');
for (const suffix of ['.mjs', '.d.mts']) {
    assert.deepEqual(readFileSync(join(out, 'unit' + suffix)), readFileSync(join(out, 'repeat' + suffix)));
}
const declarations = readFileSync(join(out, 'unit.d.mts'), 'utf8');
assert(declarations.endsWith('export function save_fresh(p0: number): void;\n'));
const {save_fresh} = await import(pathToFileURL(join(out, 'unit.mjs')));
const {install} = await import(pathToFileURL(host));
const writes = [];
const records = new Set();
const arrays = new Set();
const originalFailure = new Error('original persistence failure');
install((key, record) => {
    assert.equal(key, 'fixture');
    assert.equal(Object.getPrototypeOf(record), Object.prototype);
    assert.deepEqual(Object.keys(record), ['version', 'next_id', 'tasks']);
    assert.equal(record.version, 1);
    assert.deepEqual(record.tasks, []);
    assert(!records.has(record) && !arrays.has(record.tasks));
    const nextId = record.next_id;
    writes.push(nextId);
    records.add(record);
    arrays.add(record.tasks);
    record.next_id = 3;
    record.tasks.push({id: 1, completed: false, title: 'host change'});
    if (nextId === 14) throw originalFailure;
});
for (const number of [0, 9, 0xffffffff]) assert.equal(save_fresh(number), undefined);
assert.throws(() => save_fresh(14), failure => failure === originalFailure);
assert.deepEqual(writes, [0, 9, 0xffffffff, 14]);

const controls = [
    ['without-row-release', fixture + '-without-row-release.llbc',
        'wire release lacks a closed scalar element and no-custom-drop witness'],
    ['custom-drop', fixture + '-custom-drop.llbc',
        'unexpected generated wire drop locals'],
];
for (const [label, source, diagnostic] of controls) {
    requireLeanRejection(emit(source, label), label, diagnostic);
    assert(!existsSync(join(out, label + '.mjs')) && !existsSync(join(out, label + '.d.mts')));
}
console.log('LLBC fresh host record: 4 native/Oxc cases, exact bytes, 2 paired source refusals');
