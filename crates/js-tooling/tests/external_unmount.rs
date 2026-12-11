//! AST-builder evidence for the live public unmount sequence. The subject
//! module is generated with Oxc; only the independent observer/host is JS.
use js_tooling::{
    Binary, BuildError, Expr, GeneratedModule, ModuleBuilder, RecordSchema, SchemaType, Stmt,
    analyse_module,
};
use std::{
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

fn module() -> GeneratedModule {
    let mut module = ModuleBuilder::new();
    let host = module
        .import_named("./dom-checked.mjs", "dom_unlisten", "checked_unlisten")
        .unwrap();
    let unmount = module.symbol("unmount").unwrap();
    let app = module.symbol("app").unwrap();
    let length_view = module.symbol("length_view").unwrap();
    let removal_view = module.symbol("removal_view").unwrap();
    let removed = module.symbol("removed").unwrap();
    let zero = module.symbol("zero").unwrap();

    let raw = module.admit_schema_field("raw");
    let listeners = module.admit_schema_field("listeners");
    let length = module.admit_schema_field("length");
    let (text, text_guard) = SchemaType::text(&mut module).unwrap();
    let task = RecordSchema::new(vec![
        (module.admit_schema_field("id"), SchemaType::U32),
        (module.admit_schema_field("done"), SchemaType::Bool),
        (module.admit_schema_field("title"), text),
    ])
    .unwrap();
    let listener = RecordSchema::new(vec![(raw.clone(), SchemaType::U32)]).unwrap();
    let (tasks, tasks_guard) = SchemaType::vector(&mut module, &SchemaType::Record(task)).unwrap();
    let (listener_vector, listener_guard) =
        SchemaType::vector(&mut module, &SchemaType::Record(listener)).unwrap();
    let model = RecordSchema::new(vec![
        (module.admit_schema_field("tasks"), tasks),
        (module.admit_schema_field("next_id"), SchemaType::U32),
        (
            module.admit_schema_field("filter"),
            SchemaType::enumeration(vec![0, 1, 2]).unwrap(),
        ),
    ])
    .unwrap();
    let app_schema = RecordSchema::new(vec![
        (
            module.admit_schema_field("model"),
            SchemaType::Record(model),
        ),
        (
            module.admit_schema_field("editing"),
            SchemaType::optional(&module, SchemaType::U32),
        ),
        (listeners.clone(), listener_vector),
    ])
    .unwrap();

    let function = Stmt::function(
        &unmount,
        vec![app.clone()],
        vec![
            Stmt::check_rust_value(app_schema.predicate(&app)),
            Stmt::constant(&zero, Expr::number(0).unwrap()),
            Stmt::while_(
                Expr::boolean(true),
                vec![
                    Stmt::constant(&length_view, Expr::schema_field_read(&app, &listeners)),
                    Stmt::if_else(
                        Expr::logical_not(Expr::binary(
                            Binary::Less,
                            Expr::local(&zero),
                            Expr::schema_field_read(&length_view, &length),
                        )),
                        vec![Stmt::return_(Expr::unit())],
                        vec![],
                    ),
                    Stmt::constant(&removal_view, Expr::schema_field_read(&app, &listeners)),
                    Stmt::checked_wire_array_remove(&removed, &removal_view, &zero),
                    Stmt::expression(Expr::call(
                        Expr::local(&host),
                        vec![Expr::schema_field_read(&removed, &raw)],
                    )),
                ],
            ),
        ],
    );
    module
        .finish(
            vec![text_guard, tasks_guard, listener_guard, function],
            vec![("unmount".into(), unmount)],
        )
        .unwrap()
}

const HARNESS_START: &str = r#"
import assert from 'node:assert/strict';
import {copyFile, mkdtemp, rm, writeFile} from 'node:fs/promises';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
let source = '';
for await (const chunk of process.stdin) source += chunk;
const folder = await mkdtemp(join(tmpdir(), 'external-unmount-'));
try {
    const checkedModule = join(folder, 'dom-checked.mjs');
    if (process.argv[1]) {
        await copyFile(process.argv[1], checkedModule);
    } else {
        await writeFile(checkedModule, `
export const calls = [];
export let failure;
export function setFailure(error) { failure = error; }
export function dom_unlisten(...args) {
    if (args.length !== 1) throw new TypeError('Invalid DOM boundary value: expected arity');
    const [id] = args;
    if (!(Number.isInteger(id) && id >= 0 && id <= 0xffffffff)) {
        throw new TypeError('Invalid DOM boundary value: expected u32');
    }
    calls.push(id);
    if (failure) throw failure;
}`);
    }
    const subject = join(folder, 'fixture.mjs');
    await writeFile(subject, source);
    const {unmount} = await import(pathToFileURL(subject));
    const host = await import(pathToFileURL(checkedModule));
    const plain = (listeners = []) => ({model:{tasks:[], next_id:1, filter:0}, editing:null, listeners});
"#;

const HARNESS_END: &str = r#"
} finally {
    await rm(folder, {recursive:true, force:true});
}
"#;

fn run(checked_host: Option<&Path>, observations: &str) {
    let fixture = module();
    let script = format!("{HARNESS_START}{observations}{HARNESS_END}");
    let mut command = Command::new("node");
    command.args(["--input-type=module", "-e", &script]);
    if let Some(path) = checked_host {
        command.arg(path);
    }
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(fixture.source().as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn fixed_admission_error_and_external_body_are_deterministic_and_hygienic() {
    let generated = module();
    let source = generated.source();
    assert_eq!(source, module().source());
    assert_eq!(&analyse_module(source).unwrap(), generated.scopes());
    assert_eq!(
        generated.scopes().unresolved,
        ["Array", "Error", "Number", "Object", "TypeError"]
    );
    assert!(source.contains(r#"from "./dom-checked.mjs""#));
    assert!(source.contains(r#"new TypeError("Invalid Rust value")"#));
    assert_eq!(source.matches(".splice(").count(), 1);
    assert_eq!(source.matches(r#"["listeners"]"#).count(), 3);
    assert_eq!(source.matches(r#"["raw"]"#).count(), 4);
    assert!(source.find(".splice(").unwrap() < source.rfind(r#"["raw"]"#).unwrap());

    let mut owner = ModuleBuilder::new();
    let unrelated = ModuleBuilder::new().admit_schema_field("value");
    let root = owner.symbol("root").unwrap();
    let function = owner.symbol("guard").unwrap();
    assert_eq!(
        owner
            .finish(
                vec![Stmt::function(
                    &function,
                    vec![root.clone()],
                    vec![Stmt::check_rust_value(Expr::schema_field_read(
                        &root, &unrelated
                    ))]
                )],
                vec![("guard".into(), function)],
            )
            .unwrap_err(),
        BuildError::ForeignSchemaField
    );
}

#[test]
fn full_guard_keeps_legacy_proxy_order_and_admits_caller_identities() {
    run(
        None,
        r#"
    const trace = [];
    const wrap = (value,path) => new Proxy(value,{
        get(target,key,receiver) {
            if (typeof key === 'string') trace.push('get '+path+'.'+key);
            return Reflect.get(target,key,receiver);
        },
        getOwnPropertyDescriptor(target,key) {
            trace.push('own '+path+'.'+String(key));
            return Reflect.getOwnPropertyDescriptor(target,key);
        },
    });
    const model = wrap({tasks:wrap([],'app.model.tasks'),next_id:1,filter:0},'app.model');
    const app = wrap({model,editing:null,listeners:wrap([],'app.listeners')},'app');
    assert.equal(unmount(app, 'ignored'), undefined);
    assert.deepEqual(trace, [
        'own app.model','get app.model','get app.model','get app.model','get app.model',
        'own app.model.tasks','get app.model','get app.model.tasks','get app.model.tasks.length',
        'get app.model','own app.model.next_id','get app.model','get app.model.next_id',
        'get app.model','get app.model.next_id','get app.model','get app.model.next_id',
        'get app.model','own app.model.filter',
        'get app.model','get app.model.filter','own app.editing','get app.editing',
        'own app.listeners','get app.listeners','get app.listeners.length',
        'get app.listeners','get app.listeners.length',
    ]);
    const invalid = error => error.constructor === TypeError && error.message === 'Invalid Rust value';
    assert.throws(() => unmount(null), invalid);
    let inheritedReads = 0;
    const inherited = Object.create({get model(){inheritedReads++;return model;}});
    assert.throws(() => unmount(inherited), invalid);
    assert.equal(inheritedReads,0);
    for (const Kind of [TypeError, RangeError, Error]) {
        const marker = new Kind('original guard failure');
        const failing = plain();
        Object.defineProperty(failing,'model',{get(){throw marker;}});
        assert.throws(() => unmount(failing), error => error === marker);
    }
    const shared = {id:-0,done:false,title:'🦀'};
    const alias = Object.assign(Object.create({inheritedExtra:1}),plain());
    alias.extra = {cycle:alias};
    alias.model.tasks = [shared,shared];
    alias.model.next_id = -0;
    assert.equal(unmount(alias),undefined);
    assert.equal(alias.model.tasks[0],alias.model.tasks[1]);
    assert.ok(Object.is(alias.model.next_id,-0));
    assert.deepEqual(host.calls,[]);
"#,
    );
}

#[test]
fn mutation_is_live_and_precedes_each_late_getter_or_host_failure() {
    run(
        None,
        r#"
    const shared = [{raw:1},{raw:2}];
    const app = plain(shared);
    const alias = {...app, editing:{value:9}};
    assert.equal(unmount(alias),undefined);
    assert.equal(app.listeners,shared);
    assert.equal(alias.listeners,shared);
    assert.deepEqual(shared,[]);
    assert.equal(app.editing,null);
    assert.equal(alias.editing.value,9);
    assert.deepEqual(host.calls.splice(0),[1,2]);

    for (const Kind of [TypeError, RangeError, Error]) {
        const error = new Kind('removed listener raw');
        const listeners = [];
        const trace = [];
        const first = {get raw(){
            const present = listeners.includes(first);
            trace.push(present ? 'raw before removal' : 'raw after removal');
            if (!present) throw error;
            return 1;
        }};
        const second = {raw:2};
        listeners.push(first,second);
        const app = plain(listeners);
        assert.throws(() => unmount(app), caught => caught === error);
        assert.equal(app.listeners,listeners);
        assert.equal(listeners[0],second);
        assert.deepEqual(trace,[
            'raw before removal','raw before removal','raw before removal','raw after removal',
        ]);
        assert.deepEqual(host.calls,[]);
    }

    let coercions = 0;
    for (const late of [0n, '1', Symbol('id'), {[Symbol.toPrimitive](){coercions++;return 1;}}]) {
        let reads = 0;
        const listeners = [{get raw(){return ++reads <= 3 ? 1 : late;}}, {raw:2}];
        assert.throws(
            () => unmount(plain(listeners)),
            error => error.constructor === TypeError &&
                error.message === 'Invalid DOM boundary value: expected u32',
        );
        assert.deepEqual(listeners.map(listener => listener.raw),[2]);
        assert.equal(reads,4);
        assert.deepEqual(host.calls,[]);
    }
    assert.equal(coercions,0);

    const marker = new Error('host failed');
    host.setFailure(marker);
    const listeners = [{raw:7},{raw:8}];
    assert.throws(() => unmount(plain(listeners)), error => error === marker);
    assert.deepEqual(listeners,[{raw:8}]);
    assert.deepEqual(host.calls,[7]);
"#,
    );
}

#[test]
fn external_comparisons_and_splice_capture_have_independent_ordered_effects() {
    run(
        None,
        r#"
    const trace = [];
    const length = (site,value) => ({[Symbol.toPrimitive](hint){
        trace.push(site+'.coerce.'+hint);
        return value;
    }});
    const removed = {get raw(){trace.push('removed.raw');return 17;}};
    const backing = [removed];
    const replacement = new Proxy([{raw:91}],{get(target,key,receiver){
        if (key === 'length') {trace.push('replacement.length');return 0;}
        return Reflect.get(target,key,receiver);
    }});
    let current;
    const captured = new Proxy(backing,{get(target,key){
        trace.push('captured.'+String(key));
        if (key === 'length') {
            current = replacement;
            // Legacy 0 >= NaN is false. It must still enter splice.
            return length('captured',NaN);
        }
        assert.equal(key,'splice');
        return function(index,count) {
            trace.push('splice.call');
            assert.equal(this,captured);
            assert.ok(Object.is(index,0));
            assert.equal(count,1);
            const result = target.splice(index,count);
            return new Proxy(result,{get(result,key,receiver){
                trace.push('result.'+String(key));
                return Reflect.get(result,key,receiver);
            }});
        };
    }});
    const header = new Proxy([removed],{get(_,key){
        trace.push('header.'+String(key));
        assert.equal(key,'length');
        return length('header','1');
    }});
    current = captured;
    const guard = [];
    const app = plain();
    let reads = 0;
    Object.defineProperty(app,'listeners',{get(){
        trace.push('app.listeners');
        return [guard,header][reads++] ?? current;
    }});
    assert.equal(unmount(app),undefined);
    assert.deepEqual(trace,[
        'app.listeners','app.listeners','header.length','header.coerce.number',
        'app.listeners','captured.length','captured.coerce.number','captured.splice','splice.call',
        'result.0','removed.raw','app.listeners','replacement.length',
    ]);
    assert.deepEqual(backing,[]);
    assert.equal(replacement[0].raw,91);
    assert.deepEqual(host.calls.splice(0),[17]);

    let captures = 0;
    const stale = plain();
    const positive = [{raw:1}];
    const shorter = new Proxy([], {get(target,key,receiver){
        assert.equal(key,'length','failed bounds must stop before the method lookup');
        return Reflect.get(target,key,receiver);
    }});
    Object.defineProperty(stale,'listeners',{get(){return [[],positive,shorter][captures++];}});
    assert.throws(() => unmount(stale), error => error.constructor === Error && error.message === 'Rust panic');
    assert.equal(captures,3);
    assert.deepEqual(positive,[{raw:1}]);

    for (const value of [NaN,{[Symbol.toPrimitive](){throw removed;}}]) {
        let reads = 0;
        const app = plain();
        Object.defineProperty(app,'listeners',{get(){
            return [[],{get length(){return value;}}][reads++];
        }});
        if (Number.isNaN(value)) assert.equal(unmount(app),undefined);
        else assert.throws(() => unmount(app), error => error === removed);
        assert.equal(reads,2);
    }
    assert.deepEqual(host.calls,[]);
"#,
    );
}

#[test]
fn custom_splice_result_can_throw_after_the_mutation_without_reading_raw() {
    run(
        None,
        r#"
    const trace = [];
    const failure = new RangeError('result index');
    const first = {get raw(){trace.push('raw');return 1;}};
    const second = {raw:2};
    const backing = [first,second];
    let reads = 0;
    const array = new Proxy(backing,{get(target,key,receiver){
        if (key !== 'splice') return Reflect.get(target,key,receiver);
        trace.push('splice get');
        return function(index,count) {
            trace.push('splice call');
            assert.equal(this,array);
            target.splice(index,count);
            return {get 0(){trace.push('result 0');throw failure;}};
        };
    }});
    const app = plain();
    Object.defineProperty(app,'listeners',{get(){return reads++ === 0 ? [] : array;}});
    assert.throws(() => unmount(app), error => error === failure);
    assert.deepEqual(trace,['splice get','splice call','result 0']);
    assert.deepEqual(backing,[second]);
    assert.deepEqual(host.calls,[]);
"#,
    );
}

#[test]
#[ignore = "requires a frozen generated dom-checked.mjs and only uses Node EventTarget"]
fn existing_checked_host_finally_detaches_even_after_a_late_getter_failure() {
    let source = std::path::PathBuf::from(std::env::var_os("FROZEN_CHECKED_DOM_MODULE").unwrap());
    run(
        Some(&source),
        r#"
    globalThis.window = new EventTarget();
    const event = () => new Event('fixture-unmount');
    let delivered = 0;
    let unmounts = 0;
    const scoped = (make, after) => host.start(
        () => make(
            host.dom_listen(0, 'fixture-unmount', 99),
            host.dom_listen(0, 'fixture-unmount', 99),
        ),
        () => { delivered++; },
        app => { unmounts++; after(app); return unmount(app); },
    );
    const failure = new TypeError('removed listener raw');
    const trace = [];
    const listeners = [];
    const app = plain(listeners);
    const stop = scoped((firstId,secondId) => {
        const first = {get raw(){
            const present = listeners.includes(first);
            trace.push(present ? 'raw before removal' : 'raw after removal');
            if (!present) throw failure;
            return firstId;
        }};
        listeners.push(first,{raw:secondId});
        return app;
    }, seen => assert.equal(seen,app));
    assert.throws(stop, error => error === failure);
    assert.equal(app.listeners,listeners);
    assert.deepEqual(listeners,[{raw:2}]);
    assert.deepEqual(trace,[
        'raw before removal','raw before removal','raw before removal','raw after removal',
    ]);
    stop();
    assert.equal(unmounts,1);
    window.dispatchEvent(event());
    assert.equal(delivered,0);

    const normal = plain();
    const original = normal.listeners;
    const complete = scoped((firstId,secondId) => {
        original.push({raw:firstId},{raw:secondId});
        return normal;
    }, seen => assert.equal(seen,normal));
    assert.equal(complete(),undefined);
    assert.equal(complete(),undefined);
    assert.equal(unmounts,2);
    assert.equal(normal.listeners,original);
    assert.deepEqual(original,[]);
    assert.equal(unmount(normal),undefined);
    window.dispatchEvent(event());
    assert.equal(delivered,0);
"#,
    );
}
