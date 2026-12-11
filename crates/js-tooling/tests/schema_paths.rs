//! Generic restricted-AST observations, not a public App guard or type proof.
use js_tooling::{Binary, BuildError, Expr, ModuleBuilder, Stmt, Typeof};
use std::{
    io::Write,
    process::{Command, Stdio},
};

fn run(source: &str, checks: &str) {
    let script = format!(
        "let source='';for await(const chunk of process.stdin)source+=chunk;const m=await import('data:text/javascript,'+encodeURIComponent(source));const assert=(await import('node:assert/strict')).default;{checks}"
    );
    let mut child = Command::new("node")
        .args(["--input-type=module", "-e", &script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(source.as_bytes())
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
fn nested_own_checks_short_circuit_without_caching_paths_or_requiring_plain_prototypes() {
    let mut b = ModuleBuilder::new();
    let f = b.symbol("qualifies").unwrap();
    let root = b.symbol("root").unwrap();
    let branch = b.admit_schema_field("branch");
    let ready = b.admit_schema_field("ready");
    let module = b
        .finish(
            vec![Stmt::function(
                &f,
                vec![root.clone()],
                vec![
                    Stmt::if_else(
                        Expr::schema_path_has_own(&root, &[], &branch),
                        vec![Stmt::if_else(
                            Expr::binary(
                                Binary::NotEqual,
                                Expr::schema_path_read(&root, std::slice::from_ref(&branch)),
                                Expr::null(),
                            ),
                            vec![Stmt::if_else(
                                Expr::schema_path_has_own(
                                    &root,
                                    std::slice::from_ref(&branch),
                                    &ready,
                                ),
                                vec![Stmt::return_(Expr::binary(
                                    Binary::Equal,
                                    Expr::schema_path_read(&root, &[branch.clone(), ready]),
                                    Expr::boolean(true),
                                ))],
                                vec![],
                            )],
                            vec![],
                        )],
                        vec![],
                    ),
                    Stmt::return_(Expr::boolean(false)),
                ],
            )],
            vec![("qualifies".into(), f)],
        )
        .unwrap();
    assert_eq!(module.scopes().unresolved, vec!["Object"]);
    assert_eq!(module.source().matches("Object.hasOwn").count(), 2);
    run(
        module.source(),
        r#"
let trace=[];
const child=new Proxy({ready:true},{getOwnPropertyDescriptor(t,k){trace.push('own child.'+k);return Reflect.getOwnPropertyDescriptor(t,k);},get(t,k,r){trace.push('get child.'+k);return Reflect.get(t,k,r);}});
const root=new Proxy({branch:child},{getOwnPropertyDescriptor(t,k){trace.push('own root.'+k);return Reflect.getOwnPropertyDescriptor(t,k);},get(t,k,r){trace.push('get root.'+k);return Reflect.get(t,k,r);}});
assert.equal(m.qualifies(root),true);
assert.deepEqual(trace,['own root.branch','get root.branch','get root.branch','own child.ready','get root.branch','get child.ready']);
let reads=0;
assert.equal(m.qualifies(Object.create({get branch(){reads++;throw Error('inherited');}})),false);assert.equal(reads,0);
assert.equal(m.qualifies({branch:null}),false);
assert.equal(m.qualifies({branch:Object.create({get ready(){reads++;throw Error('inherited');}})}),false);assert.equal(reads,0);
const custom=Object.assign(Object.create({unrelated:1}),{branch:Object.assign(Object.create({unrelated:2}),{ready:true})});
assert.equal(m.qualifies(custom),true);
let calls=0;const variants=[{ready:false},{ready:false},{ready:true}];
assert.equal(m.qualifies({get branch(){return variants[calls++];}}),true);assert.equal(calls,3);
for(const failure of [new TypeError('read'),new RangeError('read'),new Error('read')]){
 calls=0;assert.throws(()=>m.qualifies({get branch(){calls++;if(calls===2)throw failure;return child;}}),e=>e===failure);assert.equal(calls,2);
 assert.throws(()=>m.qualifies({branch:new Proxy({ready:true},{getOwnPropertyDescriptor(){throw failure;}})}),e=>e===failure);
}
assert.throws(()=>m.qualifies(null),TypeError);
"#,
    );
}

#[test]
fn repeated_deep_paths_evaluate_each_segment_in_order_and_empty_path_retains_identity() {
    let mut b = ModuleBuilder::new();
    let f = b.symbol("observe").unwrap();
    let root = b.symbol("root").unwrap();
    let path = [
        b.admit_schema_field("branch"),
        b.admit_schema_field("child"),
        b.admit_schema_field("value"),
    ];
    let module = b
        .finish(
            vec![Stmt::function(
                &f,
                vec![root.clone()],
                vec![Stmt::return_(Expr::record(vec![
                    Expr::schema_path_read(&root, &[]),
                    Expr::schema_path_read(&root, &path),
                    Expr::schema_path_read(&root, &path),
                ]))],
            )],
            vec![("observe".into(), f)],
        )
        .unwrap();
    assert!(module.scopes().unresolved.is_empty());
    run(
        module.source(),
        r#"
let events=[],reads=0;
const root={get branch(){events.push('branch');const n=++reads;return {get child(){events.push('child'+n);return {get value(){events.push('value'+n);return n;}};}};}};
const out=m.observe(root);assert.equal(out[0],root);assert.deepEqual(out.slice(1),[1,2]);assert.deepEqual(events,['branch','child1','value1','branch','child2','value2']);
for(const failure of [new TypeError('child'),new Error('child')]){
 events=[];assert.throws(()=>m.observe({get branch(){events.push('branch');return {get child(){events.push('child');throw failure;}};}}),e=>e===failure);assert.deepEqual(events,['branch','child']);
}
assert.throws(()=>m.observe({branch:{child:null}}),TypeError);
"#,
    );
}

#[test]
fn own_checks_use_literal_labels_and_descriptor_semantics_without_reading_the_value() {
    let mut b = ModuleBuilder::new();
    let f = b.symbol("owns").unwrap();
    let root = b.symbol("root").unwrap();
    let labels = [
        "__proto__",
        "constructor",
        "quote\"\\\n\0🦀",
        r#"x"];globalThis.injected=true;//"#,
    ];
    let keys = labels
        .iter()
        .map(|s| b.admit_schema_field(*s))
        .collect::<Vec<_>>();
    let module = b
        .finish(
            vec![Stmt::function(
                &f,
                vec![root.clone()],
                vec![Stmt::return_(Expr::record(
                    keys.iter()
                        .map(|key| Expr::schema_path_has_own(&root, &[], key))
                        .collect(),
                ))],
            )],
            vec![("owns".into(), f)],
        )
        .unwrap();
    run(
        module.source(),
        r#"
const keys=['__proto__','constructor','quote"\\\n\u0000🦀','x"];globalThis.injected=true;//'];
const object=Object.create(null);for(const key of keys)Object.defineProperty(object,key,{get(){throw Error('must not read value');},configurable:true});
let events=[];const proxy=new Proxy(object,{getOwnPropertyDescriptor(t,k){events.push(k);return Reflect.getOwnPropertyDescriptor(t,k);},get(){throw Error('must not get');}});
assert.deepEqual(m.owns(proxy),[true,true,true,true]);assert.deepEqual(events,keys);
assert.deepEqual(m.owns(Object.create(object)),[false,false,false,false]);assert.equal(globalThis.injected,undefined);
"#,
    );
}

#[test]
fn every_path_label_final_label_and_root_scope_must_belong_to_the_module() {
    for mode in 0..6 {
        let mut b = ModuleBuilder::new();
        let mut foreign = ModuleBuilder::new();
        let f = b.symbol("f").unwrap();
        let root = b.symbol("root").unwrap();
        let other = foreign.symbol("root").unwrap();
        let local = b.admit_schema_field("local");
        let bad = foreign.admit_schema_field("foreign");
        let path = match mode {
            0 => vec![bad.clone(), local.clone()],
            1 => vec![local.clone(), bad.clone()],
            _ => vec![local.clone()],
        };
        let field = if mode == 2 { &bad } else { &local };
        let receiver = if mode == 3 { &other } else { &root };
        let expr = if mode == 5 {
            Expr::schema_path_read(receiver, &[bad])
        } else {
            Expr::schema_path_has_own(receiver, &path, field)
        };
        let params = if mode == 4 {
            vec![]
        } else {
            vec![root.clone()]
        };
        let result = b.finish(
            vec![Stmt::function(&f, params, vec![Stmt::return_(expr)])],
            vec![("f".into(), f)],
        );
        match mode {
            0..=2 | 5 => assert_eq!(result.unwrap_err(), BuildError::ForeignSchemaField),
            3 => assert_eq!(result.unwrap_err(), BuildError::ForeignSymbol),
            4 => assert!(matches!(result.unwrap_err(), BuildError::OutOfScope(_))),
            _ => assert!(result.is_ok()),
        }
    }
}

#[test]
fn old_single_field_api_has_exactly_the_same_generated_bytes_as_one_segment_path() {
    let generate = |path: bool| {
        let mut b = ModuleBuilder::new();
        let f = b.symbol("read").unwrap();
        let root = b.symbol("root").unwrap();
        let key = b.admit_schema_field("value");
        let read = if path {
            Expr::schema_path_read(&root, &[key])
        } else {
            Expr::schema_field_read(&root, &key)
        };
        b.finish(
            vec![Stmt::function(&f, vec![root], vec![Stmt::return_(read)])],
            vec![("read".into(), f)],
        )
        .unwrap()
    };
    assert_eq!(generate(false).source(), generate(true).source());
}

#[test]
fn fixed_predicates_keep_operand_evaluation_and_short_circuit_order() {
    let mut builder = ModuleBuilder::new();
    let function = builder.symbol("qualifies").unwrap();
    let root = builder.symbol("root").unwrap();
    let head = builder.admit_schema_field("head");
    let tail = builder.admit_schema_field("tail");
    let count = builder.admit_schema_field("count");
    let predicate = Expr::logical_and(
        Expr::logical_and(
            Expr::typeof_is(Expr::schema_field_read(&root, &head), Typeof::Object),
            Expr::logical_not(Expr::is_array(Expr::schema_field_read(&root, &tail))),
        ),
        Expr::is_integer(Expr::schema_field_read(&root, &count)),
    );
    let module = builder
        .finish(
            vec![Stmt::function(
                &function,
                vec![root],
                vec![Stmt::return_(predicate)],
            )],
            vec![("qualifies".into(), function)],
        )
        .unwrap();
    assert_eq!(module.scopes().unresolved, ["Array", "Number"]);
    run(
        module.source(),
        r#"
const events = [];
const observe = (head, tail, count) => ({
    get head() { events.push('head'); return head; },
    get tail() { events.push('tail'); return tail; },
    get count() { events.push('count'); return count; },
});
assert.equal(m.qualifies(observe({}, {}, 1)), true);
assert.deepEqual(events.splice(0), ['head', 'tail', 'count']);
assert.equal(m.qualifies(observe(null, [], 0)), false);
assert.deepEqual(events.splice(0), ['head', 'tail']);
assert.equal(m.qualifies(observe(true, {}, 0)), false);
assert.deepEqual(events.splice(0), ['head']);
const revoked = Proxy.revocable([], {});
revoked.revoke();
assert.throws(() => m.qualifies(observe({}, revoked.proxy, 0)), TypeError);
assert.deepEqual(events, ['head', 'tail']);
"#,
    );
}

#[test]
fn nested_structural_guards_match_legacy_own_get_and_short_circuit_order() {
    use js_tooling::{RecordSchema, SchemaType};

    let mut builder = ModuleBuilder::new();
    let function = builder.symbol("qualifies").unwrap();
    let root = builder.symbol("root").unwrap();
    let limits =
        RecordSchema::new(vec![(builder.admit_schema_field("count"), SchemaType::U32)]).unwrap();
    let settings = RecordSchema::new(vec![
        (builder.admit_schema_field("ready"), SchemaType::Bool),
        (
            builder.admit_schema_field("limits"),
            SchemaType::Record(limits),
        ),
    ])
    .unwrap();
    let schema = RecordSchema::new(vec![(
        builder.admit_schema_field("settings"),
        SchemaType::Record(settings),
    )])
    .unwrap();
    let module = builder
        .finish(
            vec![Stmt::function(
                &function,
                vec![root.clone()],
                vec![Stmt::return_(schema.predicate(&root))],
            )],
            vec![("qualifies".into(), function)],
        )
        .unwrap();
    assert_eq!(module.scopes().unresolved, ["Array", "Number", "Object"]);
    run(
        module.source(),
        r#"
function legacy(value) {
    return value !== null && typeof value === 'object' && !Array.isArray(value)
        && Object.hasOwn(value, 'settings')
        && value.settings !== null && typeof value.settings === 'object' && !Array.isArray(value.settings)
        && Object.hasOwn(value.settings, 'ready') && typeof value.settings.ready === 'boolean'
        && Object.hasOwn(value.settings, 'limits')
        && value.settings.limits !== null && typeof value.settings.limits === 'object'
        && !Array.isArray(value.settings.limits) && Object.hasOwn(value.settings.limits, 'count')
        && Number.isInteger(value.settings.limits.count)
        && value.settings.limits.count >= 0 && value.settings.limits.count <= 0xffffffff;
}
function observe(trace, input, label) {
    return new Proxy(input, {
        getOwnPropertyDescriptor(target, key) {
            trace.push('own ' + label + '.' + key);
            return Reflect.getOwnPropertyDescriptor(target, key);
        },
        get(target, key, receiver) {
            trace.push('get ' + label + '.' + key);
            return Reflect.get(target, key, receiver);
        },
    });
}
function fixture(trace) {
    const extra = {get extra(){ throw Error('extra fields are not observed'); }};
    const limits = observe(trace, Object.assign(Object.create(extra), {count:-0}), 'limits');
    const settings = observe(trace, Object.assign(Object.create(extra), {ready:false, limits}), 'settings');
    return observe(trace, Object.assign(Object.create(extra), {
        settings,
        hasOwnProperty() { throw Error('shadowed instance method'); },
    }), 'root');
}
const expected = [
    'own root.settings',
    'get root.settings', 'get root.settings', 'get root.settings',
    'get root.settings', 'own settings.ready',
    'get root.settings', 'get settings.ready',
    'get root.settings', 'own settings.limits',
    'get root.settings', 'get settings.limits',
    'get root.settings', 'get settings.limits',
    'get root.settings', 'get settings.limits',
    'get root.settings', 'get settings.limits', 'own limits.count',
    'get root.settings', 'get settings.limits', 'get limits.count',
    'get root.settings', 'get settings.limits', 'get limits.count',
    'get root.settings', 'get settings.limits', 'get limits.count',
];
for (const accepts of [legacy, m.qualifies]) {
    let trace = [];
    assert.equal(accepts(fixture(trace)), true);
    assert.deepEqual(trace, expected);

    trace = [];
    const inherited = Object.create({get settings() { throw Error('inherited field read'); }});
    assert.equal(accepts(observe(trace, inherited, 'root')), false);
    assert.deepEqual(trace, ['own root.settings']);
    for (const bad of [null, undefined, [], 0, 'text', () => ({})]) {
        assert.equal(accepts(bad), false);
        trace = [];
        const wrong = {get limits() { throw Error('must stop before limits'); }, ready: bad};
        assert.equal(accepts(observe(trace, {settings:wrong}, 'root')), false);
        assert.deepEqual(trace, ['own root.settings', 'get root.settings',
            'get root.settings', 'get root.settings', 'get root.settings', 'get root.settings']);
    }
    for (const failure of [new TypeError('getter'), new RangeError('getter'), new Error('getter')]) {
        for (let at = 1; at <= 3; at++) {
            let count = 0;
            const data = {settings:{ready:true, limits:{get count() {
                if (++count === at) throw failure;
                return 0;
            }}}};
            assert.throws(() => accepts(data), error => error === failure);
            assert.equal(count, at);
        }
        const data = {settings:{ready:true, limits:new Proxy({}, {
            getOwnPropertyDescriptor() { throw failure; },
        })}};
        assert.throws(() => accepts(data), error => error === failure);
    }
}
"#,
    );
}

#[test]
fn u32_admission_rereads_bounds_and_uses_number_checks_for_stable_values() {
    use js_tooling::{RecordSchema, SchemaType};

    let mut builder = ModuleBuilder::new();
    let function = builder.symbol("qualifies").unwrap();
    let root = builder.symbol("root").unwrap();
    let schema =
        RecordSchema::new(vec![(builder.admit_schema_field("count"), SchemaType::U32)]).unwrap();
    let module = builder
        .finish(
            vec![Stmt::function(
                &function,
                vec![root.clone()],
                vec![Stmt::return_(schema.predicate(&root))],
            )],
            vec![("qualifies".into(), function)],
        )
        .unwrap();
    run(
        module.source(),
        r#"
const max = 0xffffffff;
for (const value of [0, -0, 1, max]) assert.equal(m.qualifies({count:value}), true);
for (const value of [-1, max+1, Infinity, -Infinity, NaN, 1.1, '1', 1n, false, new Number(1), Symbol()]) {
    assert.equal(m.qualifies({count:value}), false);
}
let reads = 0;
let coercions = 0;
const coercible = {valueOf() { coercions++; return 1; }};
assert.equal(m.qualifies({get count() { reads++; return coercible; }}), false);
assert.equal(reads, 1);
assert.equal(coercions, 0);

function legacy(value) {
    return value !== null && typeof value === 'object' && !Array.isArray(value)
        && Object.hasOwn(value, 'count') && Number.isInteger(value.count)
        && value.count >= 0 && value.count <= max;
}
for (const accepts of [legacy, m.qualifies]) {
    for (const [values, result, expectedReads] of [
        [[0, 0, max], true, 3], [[0, -1, max], false, 2],
        [[0, 0, max+1], false, 3], [[NaN, 0, 0], false, 1],
        [[0, coercible, max], true, 3],
    ]) {
        reads = coercions = 0;
        assert.equal(accepts({get count() { return values[reads++]; }}), result);
        assert.equal(reads, expectedReads);
        assert.equal(coercions, Number(values[1] === coercible));
    }
}
"#,
    );
}

#[test]
fn structural_guard_admits_only_owned_field_paths_and_unique_labels() {
    use js_tooling::{RecordSchema, SchemaType};

    let mut builder = ModuleBuilder::new();
    let outsider = ModuleBuilder::new();
    let local = builder.admit_schema_field("settings");
    let duplicate = builder.admit_schema_field("settings");
    let foreign = outsider.admit_schema_field("ready");
    assert_eq!(
        RecordSchema::new(vec![
            (local.clone(), SchemaType::Bool),
            (duplicate, SchemaType::U32),
        ])
        .unwrap_err(),
        BuildError::DuplicateProperty("settings".into()),
    );
    let child = RecordSchema::new(vec![(foreign, SchemaType::Bool)]).unwrap();
    let schema = RecordSchema::new(vec![(local, SchemaType::Record(child))]).unwrap();
    let function = builder.symbol("qualifies").unwrap();
    let root = builder.symbol("root").unwrap();
    let invalid = builder.finish(
        vec![Stmt::function(
            &function,
            vec![root.clone()],
            vec![Stmt::return_(schema.predicate(&root))],
        )],
        vec![("qualifies".into(), function)],
    );
    assert_eq!(invalid.unwrap_err(), BuildError::ForeignSchemaField);
}

#[test]
fn fixed_well_formed_text_predicate_checks_the_primitive_before_the_method() {
    let mut builder = ModuleBuilder::new();
    let function = builder.symbol("qualifies").unwrap();
    let value = builder.symbol("value").unwrap();
    let predicate = Expr::logical_or(Expr::is_null(&value), Expr::well_formed_text(&value));
    let module = builder
        .finish(
            vec![Stmt::function(
                &function,
                vec![value],
                vec![Stmt::return_(predicate)],
            )],
            vec![("qualifies".into(), function)],
        )
        .unwrap();
    assert!(module.scopes().unresolved.is_empty());
    run(
        module.source(),
        r#"
for (const text of ['', 'hello', '🦀', '\u0000']) assert.equal(m.qualifies(text), true);
for (const value of ['\uD800', '\uDC00', new String('boxed'), true, undefined, 0]) {
    assert.equal(m.qualifies(value), false);
}
const fake = {get isWellFormed(){throw Error('not a primitive');}};
assert.equal(m.qualifies(fake), false);
assert.equal(m.qualifies(null), true);
const original = Object.getOwnPropertyDescriptor(String.prototype, 'isWellFormed');
const failure = new RangeError('method');
let calls = 0;
try {
    Object.defineProperty(String.prototype, 'isWellFormed', {
        configurable: true,
        value() { calls++; assert.equal(this, 'text'); throw failure; },
    });
    assert.equal(m.qualifies(null), true);
    assert.equal(calls, 0);
    assert.throws(() => m.qualifies('text'), error => error === failure);
    assert.equal(calls, 1);
} finally {
    Object.defineProperty(String.prototype, 'isWellFormed', original);
}
"#,
    );
}
