import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdtempSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {requireProcessSuccess} from './lean_rejection.mjs';

const [emitter, input, native, stage, tsc] = process.argv.slice(2);
assert(tsc, 'expected EMITTER INPUT.llbc NATIVE STAGE TSC');
const out = mkdtempSync(join(stage, 'restore-replay-'));
const file = name => join(out, name);
writeFileSync(file('manifest.json'), JSON.stringify({
    roots: ['replay'],
    exports: [{name: 'replay', function: 0}],
    boundary: 'checked_rust_scalars',
}));
writeFileSync(file('bindings.json'), JSON.stringify({
    imports: {open_snapshot: ['./restore-host.mjs', 'open_snapshot']},
    host_signatures: {
        open_snapshot: [['u32'], '?{version:u32,next_id:u32,tasks:[{id:u32,completed:bool,title:text}]}'],
    },
}));
writeFileSync(file('restore-host.mjs'), [
    'let active;',
    'export function install(callback) { active = callback; }',
    'export function open_snapshot(mode) { return active(mode); }',
].join('\n'));
for (const name of ['restore', 'repeat']) {
    requireProcessSuccess(spawnSync(emitter, [
        'llbc', input, file('manifest.json'), file(name + '.mjs'),
        '--host-bindings', file('bindings.json'), '--wire-views',
    ], {encoding: 'utf8', timeout: 30000}), 'compile unchanged Rust restore through checked wire data');
}
for (const extension of ['.mjs', '.d.mts']) {
    assert.deepEqual(readFileSync(file('restore' + extension)), readFileSync(file('repeat' + extension)));
}
writeFileSync(file('consumer.mts'), [
    "import {replay} from './restore.mjs';",
    'const item: {id: number, done: boolean, title: string} | undefined = replay(0).tasks[0];',
    'const filter: 0 | 1 | 2 = replay(0).filter;',
    'void [item, filter];',
    "// @ts-expect-error the checked boundary requires a number",
    "replay('x');",
].join('\n'));
requireProcessSuccess(spawnSync(process.execPath, [tsc, '--strict', '--noEmit',
    '--target', 'es2024', '--module', 'NodeNext', file('consumer.mts')],
{encoding: 'utf8', timeout: 30000}), 'check the declared restore boundary');

const {replay} = await import(pathToFileURL(file('restore.mjs')));
const {install} = await import(pathToFileURL(file('restore-host.mjs')));
const task = (id, completed, title) => ({id, completed, title});
const snapshot = (version, next_id, tasks) => ({value: {version, next_id, tasks}});
const empty = {next_id: 1, filter: 0, tasks: []};
const cases = [
    null, snapshot(1, 7, []),
    snapshot(1, 9, [task(1, true, ' \u0085λ\0🚀\u3000 '), task(6, false, 'task')]),
    snapshot(2, 9, [task(1, false, 'unused')]),
    snapshot(1, 0, [task(1, false, 'unused')]),
    snapshot(1, 9, [task(1, false, 'first'), task(1, true, 'duplicate')]),
    snapshot(1, 9, [task(9, false, 'too far')]),
    snapshot(1, 9, [task(1, false, '\u00a0\t\n')]),
    snapshot(1, 0xffffffff, [task(0xfffffffe, true, 'last')]),
];
const rows = spawnSync(native, [], {encoding: 'utf8', timeout: 30000});
requireProcessSuccess(rows, 'native restore observations');
install(mode => cases[mode]);
const actual = cases.map((_, index) => {
    const converted = replay(index);
    const tasks = converted.tasks.map(row =>
        [row.id, Number(row.done), Buffer.from(row.title, 'utf8').toString('hex')].join(','));
    return [`${converted.next_id},${converted.filter}`, ...tasks].join(';');
});
assert.deepEqual(actual, rows.stdout.trimEnd().split('\n'));

function host(value) {
    install(() => ({value}));
}
const expectTask = (next_id, id, done, title) => ({
    next_id, filter: 0, tasks: [{id, done, title}],
});

const changes = [];
let reads = 0;
host({
    version: 1,
    next_id: 9,
    get tasks() {
        changes.push('tasks');
        return ++reads === 2 ? [task(2, false, ' B ')] : [task(1, true, 'A')];
    },
});
assert.deepEqual(replay(0), expectTask(9, 2, false, 'B'));
assert.deepEqual(changes, ['tasks', 'tasks', 'tasks']);

const idReads = [];
const nextIdReads = [];
host({
    version: 1,
    get next_id() {
        const value = [3, 12, 15][nextIdReads.length];
        nextIdReads.push(value);
        return value;
    },
    tasks: [{
        get id() {
            const value = [1, 2, 4, 9][idReads.length];
            idReads.push(value);
            return value;
        },
        completed: true,
        title: 'row',
    }],
});
assert.deepEqual(replay(0), expectTask(15, 4, true, 'row'));
assert.deepEqual(idReads, [1, 2, 4, 9]);
assert.deepEqual(nextIdReads, [3, 12, 15]);

const boundReads = [];
const row = task(1, true, 'unreachable');
host({
    version: 1, next_id: 9,
    tasks: new Proxy([row], {get(target, key, receiver) {
        boundReads.push(key);
        if (key === 'length') return boundReads.length === 1 ? 1 : 0;
        return Reflect.get(target, key, receiver);
    }}),
});
assert.throws(() => replay(0), {name: 'Error', message: 'Rust panic'});
assert.deepEqual(boundReads, ['length', 'length']);

for (const field of ['title', 'id', 'completed']) {
    const error = field === 'id' ? new TypeError(field) : new RangeError(field);
    host({version: 1, next_id: 9, tasks: [{
        ...task(1, true, 'row'),
        get [field]() { throw error; },
    }]});
    assert.throws(() => replay(0), caught => caught === error);
}
let readTasksBeforeReject = false;
host({version: 2, next_id: 9, get tasks() {
    readTasksBeforeReject = true;
    return [];
}});
assert.deepEqual(replay(0), empty);
assert.equal(readTasksBeforeReject, false);

console.log('LLBC unchanged Rust restore: nine native/Oxc observations, seven ordered boundary controls, repeat bytes and TypeScript');
