//! Guard-only fixture for the emitted AST and its caller-visible observations.
use js_tooling::{ArrayLength, BuildError, Expr, ModuleBuilder, RecordSchema, SchemaType, Stmt};
use std::{
    io::Write,
    process::{Command, Stdio},
};

fn check(mut builder: ModuleBuilder, schema: &RecordSchema, mut helpers: Vec<Stmt>, script: &str) {
    let guard = builder.symbol("structural_guard").unwrap();
    let root = builder.symbol("root").unwrap();
    helpers.push(Stmt::function(
        &guard,
        vec![root.clone()],
        vec![Stmt::return_(schema.predicate(&root))],
    ));
    let generated = builder
        .finish(helpers, vec![("accepts".into(), guard)])
        .unwrap();
    let harness = format!(
        "let source='';for await(const chunk of process.stdin)source+=chunk;\
         const {{accepts}}=await import('data:text/javascript,'+encodeURIComponent(source));\
         const assert=(await import('node:assert/strict')).default;{script}"
    );
    let mut child = Command::new("node")
        .args(["--input-type=module", "-e", &harness])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(generated.source().as_bytes())
        .unwrap();
    let result = child.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(result.stderr.is_empty());
}

#[test]
fn checked_vector_length_observes_each_loop_test_once_without_coercion() {
    let mut m = ModuleBuilder::new();
    let (length, helper) = ArrayLength::checked(&mut m).unwrap();
    let (rows, guard) = SchemaType::vector_with_length(&mut m, &SchemaType::Bool, &length).unwrap();
    let schema = RecordSchema::new(vec![(m.admit_schema_field("rows"), rows)]).unwrap();
    check(
        m,
        &schema,
        vec![helper, guard],
        r#"
const trace = [], token = {};
function input(last) {
    let first = true;
    return { rows: new Proxy([true], { get(a, k) {
        trace.push(k);
        if (k !== 'length') return a[k];
        if (first) { first = false; return 2 ** 32; }
        if (last === token) throw token;
        return last;
    } }) };
}
assert.equal(accepts(input(1)), true);
assert.throws(() => accepts(input(token)), e => e === token);
assert.throws(() => accepts(input({valueOf(){ throw token; }})),
    {name:'TypeError', message:'Invalid Rust value'});
assert.deepEqual(trace, Array(3).fill(['length','0','length']).flat());
"#,
    );
}

#[test]
fn narrow_length_rejects_an_unrepresentable_index_before_element_access() {
    let mut m = ModuleBuilder::new();
    let (length, helper) = ArrayLength::checked32(&mut m).unwrap();
    let (rows, guard) = SchemaType::vector_with_length(&mut m, &SchemaType::Bool, &length).unwrap();
    let schema = RecordSchema::new(vec![(m.admit_schema_field("rows"), rows)]).unwrap();
    check(
        m,
        &schema,
        vec![helper, guard],
        r#"
const rows = new Proxy([], { get(a, k) {
    assert.equal(k, 'length');
    return 2 ** 32;
} });
assert.throws(() => accepts({rows}), {name:'TypeError', message:'Invalid Rust value'});
"#,
    );
}

#[test]
fn checked_length_helper_cannot_cross_modules() {
    let (foreign, _) = ArrayLength::checked(&mut ModuleBuilder::new()).unwrap();
    for op in ["guard", "read", "remove"] {
        let mut m = ModuleBuilder::new();
        let rows = m.symbol("rows").unwrap();
        let index = m.symbol("index").unwrap();
        let result = m.symbol("result").unwrap();
        let operation = match op {
            "read" => foreign.index(&result, &rows, &index),
            "remove" => foreign.remove(&result, &rows, &index),
            _ => {
                SchemaType::vector_with_length(&mut m, &SchemaType::Bool, &foreign)
                    .unwrap()
                    .1
            }
        };
        let statements = vec![
            Stmt::constant(&rows, Expr::record(vec![])),
            Stmt::constant(&index, Expr::number(0).unwrap()),
            operation,
        ];
        assert_eq!(
            m.finish(statements, vec![]).unwrap_err(),
            BuildError::ForeignSymbol
        );
    }
}

#[test]
fn vector_and_text_helpers_check_one_argument_and_keep_ordinary_array_observations() {
    let mut builder = ModuleBuilder::new();
    let (text, text_guard) = SchemaType::text(&mut builder).unwrap();
    let (rows, rows_guard) = SchemaType::vector(&mut builder, &text).unwrap();
    let schema = RecordSchema::new(vec![
        (builder.admit_schema_field("rows"), rows),
        (builder.admit_schema_field("done"), SchemaType::Bool),
    ])
    .unwrap();
    check(
        builder,
        &schema,
        vec![text_guard, rows_guard],
        r#"
const trace = [];
function fixture(values, length, error) {
    const rows = new Proxy([], {
        get(target, key) {
            trace.push(key);
            if (key === 'length') return length();
            if (key === '1' && error) throw error;
            return values[Number(key)];
        },
    });
    let reads = 0;
    return {
        get rows() { trace.push('rows'); return ++reads === 1 ? rows : null; },
        get done() { trace.push('done'); return true; },
    };
}
const realIsArray = Array.isArray;
const argumentKinds = [];
const subject = fixture(['🦀', 'x'], () => 2);
try {
    Array.isArray = value => {
        const isArray = realIsArray(value);
        argumentKinds.push(value === subject ? 'root' : isArray ? 'rows' : 'other');
        return isArray;
    };
    assert.equal(accepts(subject), true);
} finally {
    Array.isArray = realIsArray;
}
assert.deepEqual(argumentKinds, ['root', 'rows']);
assert.deepEqual(trace.splice(0), ['rows', 'length', '0', 'length', '1', 'length', 'done']);

let lengths = 0;
assert.equal(accepts(fixture(['x'], () => [1, 2, 2][lengths++])), false);
assert.deepEqual(trace.splice(0), ['rows', 'length', '0', 'length', '1']);

lengths = 0;
assert.equal(accepts(fixture(['x'], () => [2, 1][lengths++])), true);
assert.deepEqual(trace.splice(0), ['rows', 'length', '0', 'length', 'done']);

for (const invalid of ['\uD800', '\uDC00', new String('boxed'), false, undefined]) {
    assert.equal(accepts(fixture([invalid], () => 1)), false);
    assert.deepEqual(trace.splice(0), ['rows', 'length', '0']);
}
const failure = new RangeError('array index');
assert.throws(() => accepts(fixture(['x'], () => 2, failure)), error => error === failure);
assert.deepEqual(trace.splice(0), ['rows', 'length', '0', 'length', '1']);

const noArray = {get length() { throw Error('array brand must be checked first'); }};
assert.equal(accepts({rows:noArray, done:true}), false);
assert.equal(accepts({rows:new Array(1), done:true}), false);
"#,
    );
}

#[test]
fn enum_and_option_checks_reread_paths_with_legacy_short_circuiting() {
    let builder = ModuleBuilder::new();
    assert_eq!(
        SchemaType::enumeration(vec![]).unwrap_err(),
        BuildError::EmptyEnumTags,
    );
    assert_eq!(
        SchemaType::enumeration(vec![7, 42, 7]).unwrap_err(),
        BuildError::DuplicateEnumTag(7),
    );
    let schema = RecordSchema::new(vec![
        (
            builder.admit_schema_field("tag"),
            SchemaType::enumeration(vec![7, 0, u32::MAX]).unwrap(),
        ),
        (
            builder.admit_schema_field("selection"),
            SchemaType::optional(&builder, SchemaType::U32),
        ),
    ])
    .unwrap();
    check(
        builder,
        &schema,
        vec![],
        r#"
const trace = [];
const wrap = (target, path) => new Proxy(target, {
    get(t, k, r) { trace.push('get ' + path + k); return Reflect.get(t, k, r); },
    getOwnPropertyDescriptor(t, k) {
        trace.push('own ' + path + k); return Reflect.getOwnPropertyDescriptor(t, k);
    },
});
let reads = 0;
const optional = wrap({value:0xffffffff}, '');
const state = wrap({get tag(){return [42, -0, 123][reads++];}, selection:optional}, '');
assert.equal(accepts(state), true);
assert.deepEqual(trace.splice(0), [
    'own tag','get tag','get tag','own selection','get selection','get selection',
    'get selection','get selection','own value','get selection','get value',
    'get selection','get value','get selection','get value',
]);
assert.equal(accepts(wrap({tag:0xffffffff, selection:null},'')), true);
assert.deepEqual(trace.splice(0), ['own tag','get tag','get tag','get tag','own selection','get selection']);
assert.equal(accepts(wrap({tag:'7', get selection(){throw Error('unvisited');}},'')), false);
assert.deepEqual(trace.splice(0), ['own tag','get tag','get tag','get tag']);
assert.equal(accepts({tag:7, selection:undefined}), false);
assert.equal(accepts({tag:7, selection:Object.assign([], {value:1})}), false);
assert.equal(accepts({tag:7, selection:Object.create({get value(){throw Error('inherited');}})}), false);

reads = 0;
assert.throws(() => accepts({tag:7, get selection(){return reads++ === 0 ? {} : null;}}), TypeError);
assert.equal(reads, 4);
const failure = new TypeError('option getter');
reads = 0;
assert.throws(
    () => accepts({tag:7, get selection(){if (++reads === 4) throw failure; return optional;}}),
    error => error === failure,
);
assert.equal(reads, 4);
"#,
    );
}

#[test]
fn app_schema_fixture_matches_the_frozen_validation_only_trace() {
    let mut builder = ModuleBuilder::new();
    let (text, text_guard) = SchemaType::text(&mut builder).unwrap();
    let task = RecordSchema::new(vec![
        (builder.admit_schema_field("id"), SchemaType::U32),
        (builder.admit_schema_field("done"), SchemaType::Bool),
        (builder.admit_schema_field("title"), text),
    ])
    .unwrap();
    let listener =
        RecordSchema::new(vec![(builder.admit_schema_field("raw"), SchemaType::U32)]).unwrap();
    let (tasks, tasks_guard) = SchemaType::vector(&mut builder, &SchemaType::Record(task)).unwrap();
    let (listeners, listeners_guard) =
        SchemaType::vector(&mut builder, &SchemaType::Record(listener)).unwrap();
    let model = RecordSchema::new(vec![
        (builder.admit_schema_field("tasks"), tasks),
        (builder.admit_schema_field("next_id"), SchemaType::U32),
        (
            builder.admit_schema_field("filter"),
            SchemaType::enumeration(vec![0, 1, 2]).unwrap(),
        ),
    ])
    .unwrap();
    let app = RecordSchema::new(vec![
        (
            builder.admit_schema_field("model"),
            SchemaType::Record(model),
        ),
        (
            builder.admit_schema_field("editing"),
            SchemaType::optional(&builder, SchemaType::U32),
        ),
        (builder.admit_schema_field("listeners"), listeners),
    ])
    .unwrap();
    check(
        builder,
        &app,
        vec![text_guard, tasks_guard, listeners_guard],
        r#"
// Exact validation-only observer from the frozen legacy App ABI fixture.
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
const model = wrap({tasks:wrap([],'app.model.tasks'), next_id:1, filter:0}, 'app.model');
const app = wrap({model, editing:null, listeners:wrap([],'app.listeners')}, 'app');
assert.equal(accepts(app), true);
assert.deepEqual(trace, [
    "own app.model","get app.model","get app.model","get app.model","get app.model",
    "own app.model.tasks","get app.model","get app.model.tasks","get app.model.tasks.length",
    "get app.model","own app.model.next_id","get app.model","get app.model.next_id",
    "get app.model","get app.model.next_id","get app.model","get app.model.next_id",
    "get app.model","own app.model.filter","get app.model","get app.model.filter",
    "own app.editing","get app.editing","own app.listeners","get app.listeners","get app.listeners.length",
]);

const task = {id:-0, done:false, title:'🦀'};
const valid = {
    model:{tasks:[task, task], next_id:-0, filter:2},
    editing:{value:0xffffffff},
    listeners:[{raw:0}, {raw:0xffffffff}],
};
assert.equal(accepts(valid), true);
let titleReads = 0;
const dynamicTask = {id:1, done:true, get title(){return ++titleReads === 1 ? 'text' : null;}};
assert.equal(accepts({...valid, model:{...valid.model, tasks:[dynamicTask]}}), true);
assert.equal(titleReads, 1);
assert.equal(valid.model.tasks[0], valid.model.tasks[1]);
assert.equal(Object.is(valid.model.next_id, -0), true);
assert.equal(accepts({...valid, editing:{value:-1}}), false);
assert.equal(accepts({...valid, listeners:[{raw:0.5}]}), false);
task.title='\uD800';
assert.equal(accepts(valid), false);
"#,
    );
}
