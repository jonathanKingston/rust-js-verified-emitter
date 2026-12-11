import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

let source = '';
for await (const chunk of process.stdin) source += chunk;
const data = (module) => `data:text/javascript,${encodeURIComponent(module)}`;
const { edit } = await import(data(source));
const base = pathToFileURL(process.env.LLBC_MODEL_EDIT_LEGACY);
const symbol = process.env.LLBC_MODEL_EDIT_LEGACY_SYMBOL;
const legacyText = readFileSync(base, 'utf8').replace(/from "(\.\/[^"]+)"/g,
    (_, path) => `from ${JSON.stringify(new URL(path, base).href)}`);
const { referenceEdit } = await import(data(`${legacyText}\nexport { ${symbol} as referenceEdit };`));
const original = Object.freeze({ error: 'original exception' });
const normal = ' \u0085 e\u0301\0🦀 \u3000';

function observe(run, settings) {
    const trace = [];
    const titles = { a: ['first', 'second', 'duplicate'], b: ['other', 'other second', 'other duplicate'] };
    const opaque = Object.freeze({
        [Symbol.toPrimitive]() { throw new Error('coerced an opaque ID'); },
    });
    const otherOpaque = Object.freeze({
        [Symbol.toPrimitive]() { throw new Error('coerced a distinct opaque ID'); },
    });
    function raw(value) {
        if (value === 'same object') return opaque;
        if (value === 'different object') return otherOpaque;
        return value;
    }
    let selected = 'a';
    const reads = { a: 0, b: 0 };
    const editing = settings.id ?? 9;
    const title = settings.text ?? normal;
    function event(name, ...args) {
        trace.push([name, ...args]);
        if (name === settings.switchOn) selected = 'b';
        if (name === settings.fail) throw original;
    }
    const vectors = {};
    for (const name of ['a', 'b']) {
        const ids = settings['ids_' + name] ?? [6, 9, 9];
        const rows = ids.map((id, idx) => ({
            get id() { event(`id:${name}:${idx}`); return raw(id); },
            done: false,
            get title() { throw new Error('read the old title'); },
            set title(value) {
                if (settings.writeBeforeError) titles[name][idx] = value;
                event(`write:${name}:${idx}`, value);
                titles[name][idx] = value;
            },
        }));
        vectors[name] = new Proxy(rows, {
            get(target, key) {
                if (key === 'length') {
                    const step = reads[name]++;
                    event(`length:${name}:${step}`);
                    const lengths = settings['lengths_' + name] ?? [];
                    return step < lengths.length ? lengths[step] : target.length;
                }
                event(`index:${name}:${key}`);
                return target[key];
            },
        });
    }
    const model = { get tasks() { event(`capture:${selected}`); return vectors[selected]; } };
    const editingValue = { get value() { event('payload'); return raw(editing); } };
    const app = { model: { tasks: [], next_id: 1, filter: 0 }, editing: { value: 1 } };
    let returned = null;
    globalThis.editHost = (name, args) => {
        event(name, ...args);
        if (name === 'input') {
            Object.defineProperty(app, 'model', { get() { event('model'); return model; } });
            Object.defineProperty(app, 'editing', {
                get() { event('editing'); return settings.absent ? null : editingValue; },
            });
            return title;
        }
        if (name === 'report') returned = args[0];
    };
    let error = null;
    try {
        assert.equal(run(app, 17), undefined);
    } catch (failure) {
        error = failure === original ? 'original' : String(failure);
    }
    return { trace, titles, returned, error };
}

function legacyHarness(app, handle) {
    const input = globalThis.editHost('input', [handle]);
    const model = app.model;
    const editing = app.editing;
    if (editing === null) return;
    const result = referenceEdit(model, editing.value, input);
    globalThis.editHost('report', [result]);
}

const cases = {
    firstMatch: {},
    noMatch: { id: 17 },
    noEditing: { absent: true },
    emptyVector: { ids_a: [] },
    retainedBom: { text: '\ufeff' },
    strictDifferentRepresentations: { id: '9' },
    strictSameString: { ids_a: [7, '9', '9'], id: '9' },
    exactOpaqueIdentity: { ids_a: [16, 'same object'], id: 'same object' },
    sameCoercionDifferentIdentity: { ids_a: [16, 'different object'], id: 'same object' },
    freshArray: { switchOn: 'length:a:0', ids_b: [9, 9] },
    selectedRowSurvivesLaterGetters: { switchOn: 'id:a:1' },
    shorterIndexLength: { lengths_a: [1, 0] },
    surprisingLength: { lengths_a: [null, 0] },
    inputFailure: { fail: 'input' },
    modelFailure: { fail: 'model' },
    editingFailure: { fail: 'editing' },
    payloadFailure: { fail: 'payload' },
    lengthFailure: { fail: 'length:a:0' },
    nextGuardFailure: { fail: 'length:a:2' },
    indexFailure: { fail: 'index:a:0' },
    idFailure: { fail: 'id:a:1' },
    setterFailure: { fail: 'write:a:1' },
    setterPartialWrite: { fail: 'write:a:1', writeBeforeError: true },
    laterHostFailure: { fail: 'report' },
};
for (const [name, settings] of Object.entries(cases)) {
    const expected = observe(legacyHarness, settings);
    assert.deepEqual(observe(edit, settings), expected, name);
    if (settings.fail) assert.equal(expected.error, 'original', name);
}
const hit = observe(edit, cases.firstMatch);
assert.deepEqual(hit.titles.a, ['first', 'e\u0301\0🦀', 'duplicate']);
assert(!hit.trace.some(([stage]) => stage === 'id:a:2'));
assert.deepEqual(observe(edit, cases.freshArray).titles.b, ['e\u0301\0🦀', 'other second', 'other duplicate']);
assert.equal(observe(edit, cases.shorterIndexLength).error, 'Error: Rust panic');
assert.equal(observe(edit, cases.setterPartialWrite).titles.a[1], 'e\u0301\0🦀');

const blank = { text: '\u0085 \u3000' };
const delegated = observe(edit, blank);
assert.deepEqual(delegated.trace, [['input', 17], ['model'], ['editing'], ['payload'], ['delegate'], ['report', true]]);
assert.equal(observe(edit, { ...blank, id: '9' }).returned, false);
const failed = observe(edit, { ...blank, fail: 'delegate' });
assert.equal(failed.error, 'original');
assert.equal(failed.returned, null);
assert.equal(failed.trace.at(-1)[0], 'delegate');
