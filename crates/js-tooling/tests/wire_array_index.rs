//! Runtime observation checks for indexing an already captured wire array.
use js_tooling::{BuildError, Expr, GeneratedModule, ModuleBuilder, Stmt};
use std::{
    io::Write,
    process::{Command, Stdio},
};

fn module() -> GeneratedModule {
    let mut builder = ModuleBuilder::new();
    let tasks = builder.admit_schema_field("tasks");
    let mut functions = Vec::new();
    let mut exports = Vec::new();
    for name in ["read", "capture", "observeThenRead", "readTwice"] {
        let function = builder.symbol(name).unwrap();
        let input = builder.symbol("input").unwrap();
        let index = builder.symbol("index").unwrap();
        let item = builder.symbol("item").unwrap();
        let mut body = Vec::new();
        let array = if name == "capture" {
            let array = builder.symbol("array").unwrap();
            body.push(Stmt::constant(
                &array,
                Expr::schema_field_read(&input, &tasks),
            ));
            array
        } else {
            input.clone()
        };
        let previous_length = if name == "observeThenRead" {
            let length = builder.symbol("previous_length").unwrap();
            body.push(Stmt::constant(&length, Expr::byte_slice_length(&array)));
            Some(length)
        } else {
            None
        };
        body.push(Stmt::checked_wire_array_read(&item, &array, &index));
        let result = if name == "readTwice" {
            let second = builder.symbol("second").unwrap();
            body.push(Stmt::checked_wire_array_read(&second, &array, &index));
            Expr::record(vec![Expr::local(&item), Expr::local(&second)])
        } else if let Some(length) = previous_length {
            Expr::record(vec![Expr::local(&length), Expr::local(&item)])
        } else {
            Expr::local(&item)
        };
        body.push(Stmt::return_(result));
        functions.push(Stmt::function(&function, vec![input, index], body));
        exports.push((name.into(), function));
    }
    builder.finish(functions, exports).unwrap()
}

fn run(source: &str, checks: &str) {
    let script = format!(
        "let source='';for await(const chunk of process.stdin)source+=chunk;\
         const m=await import('data:text/javascript,'+encodeURIComponent(source));\
         const assert=(await import('node:assert/strict')).default;{checks}"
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
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.stderr.is_empty());
}

#[test]
fn original_number_and_bigint_indices_read_the_same_value_and_panic_before_lookup() {
    let module = module();
    assert_eq!(module.scopes().unresolved, ["Error"]);
    run(
        module.source(),
        r#"
const panic = error => error.constructor === Error && error.message === 'Rust panic';
const item = {title: 'task'};
for (const index of [0, -0, 0n]) assert.equal(m.read([item], index), item);
assert.equal(m.read([null, item], 1n), item);
assert.throws(() => m.read([], 0), panic);

const trace = [];
const array = new Proxy([item], {
    get(target, key, receiver) {
        trace.push(key);
        return Reflect.get(target, key, receiver);
    },
});
for (const index of [1, 1n, 0xffffffffn, 9007199254740993n, 18446744073709551615n]) {
    trace.length = 0;
    assert.throws(() => m.read(array, index), panic);
    assert.deepEqual(trace, ['length']);
}
const original = Number;
let plain, wide;
try {
    globalThis.Number = () => { throw Error('index conversion must not call Number'); };
    trace.length = 0;
    plain = m.read(array, 0n);
    try { m.read(array, 9007199254740993n); } catch (error) { wide = error; }
} finally {
    globalThis.Number = original;
}
assert.equal(plain, item);
assert.ok(panic(wide));
assert.deepEqual(trace, ['length', '0', 'length']);
"#,
    );
}

#[test]
fn captured_array_identity_and_each_fresh_length_observation_are_preserved() {
    run(
        module().source(),
        r#"
const trace = [];
const first = {title:'first'}, second = {title:'second'};
const replacement = [second];
let current;
const captured = new Proxy([first], {
    get(target, key, receiver) {
        trace.push(key);
        if (key === 'length') current = replacement;
        return Reflect.get(target, key, receiver);
    },
});
current = captured;
const holder = {get tasks(){ trace.push('tasks'); return current; }};
assert.equal(m.capture(holder, 0n), first);
assert.deepEqual(trace.splice(0), ['tasks', 'length', '0']);
assert.equal(m.capture(holder, 0), second);

const changing = (lengths, values) => new Proxy([], {get(_, key) {
    trace.push(key);
    if (key === 'length') return lengths.shift();
    if (key === '0') return values.shift();
    throw Error('unexpected property ' + key);
}});
trace.length = 0;
assert.throws(() => m.observeThenRead(changing([1,0], [first]), 0),
    error => error.constructor === Error && error.message === 'Rust panic');
assert.deepEqual(trace.splice(0), ['length', 'length']);
assert.deepEqual(m.observeThenRead(changing([0,1], [first]), 0n), [0, first]);
assert.deepEqual(trace.splice(0), ['length', 'length', '0']);
const both = m.readTwice(changing([1,1], [first, second]), 0);
assert.equal(both[0], first);
assert.equal(both[1], second);
assert.deepEqual(trace, ['length', '0', 'length', '0']);
"#,
    );
}

#[test]
fn length_and_lookup_getter_exceptions_propagate_by_identity_and_in_order() {
    run(
        module().source(),
        r#"
for (const kind of [TypeError, RangeError, Error]) {
    for (const failAt of ['length', '0']) {
        const failure = new kind(failAt);
        const trace = [];
        const array = new Proxy([22], {
            get(target, key, receiver) {
                trace.push(key);
                if (key === failAt) throw failure;
                return Reflect.get(target, key, receiver);
            },
        });
        assert.throws(() => m.read(array, 0n), error => error === failure);
        assert.deepEqual(trace, failAt === 'length' ? ['length'] : ['length', '0']);
    }
}
"#,
    );
}

#[test]
fn array_index_and_destination_keep_module_ownership_and_scope() {
    for mode in 0..5 {
        let mut builder = ModuleBuilder::new();
        let mut foreign = ModuleBuilder::new();
        let entry = builder.symbol("entry").unwrap();
        let array = builder.symbol("array").unwrap();
        let index = builder.symbol("index").unwrap();
        let destination = builder.symbol("destination").unwrap();
        let outsider = foreign.symbol("outside").unwrap();
        let read = Stmt::checked_wire_array_read(
            if mode == 0 { &outsider } else { &destination },
            if mode == 1 { &outsider } else { &array },
            if mode == 2 { &outsider } else { &index },
        );
        let mut params = vec![array];
        if mode != 3 {
            params.push(index);
        }
        if mode == 4 {
            params.push(destination);
        }
        let error = builder
            .finish(vec![Stmt::function(&entry, params, vec![read])], vec![])
            .unwrap_err();
        match mode {
            0..=2 => assert_eq!(error, BuildError::ForeignSymbol),
            3 => assert!(matches!(error, BuildError::OutOfScope(_))),
            4 => assert!(matches!(error, BuildError::DuplicateBinding(_))),
            _ => unreachable!(),
        }
    }
}

#[test]
fn a_getter_cannot_rebind_the_operands_between_the_check_and_lookup() {
    for use_import in [false, true] {
        for mutable_array in [false, true] {
            let mut builder = ModuleBuilder::new();
            let entry = builder.symbol("entry").unwrap();
            let captured = builder.symbol("captured").unwrap();
            let item = builder.symbol("item").unwrap();
            let mut body = vec![];
            let reassignable = if use_import {
                builder
                    .import_named("./fixture.mjs", "live", "live")
                    .unwrap()
            } else {
                let symbol = builder.symbol("mutable").unwrap();
                body.push(Stmt::mutable(&symbol, Expr::unit()));
                symbol
            };
            let (array, index) = if mutable_array {
                (&reassignable, &captured)
            } else {
                (&captured, &reassignable)
            };
            body.push(Stmt::checked_wire_array_read(&item, array, index));
            let error = builder
                .finish(vec![Stmt::function(&entry, vec![captured], body)], vec![])
                .unwrap_err();
            assert_eq!(
                error,
                BuildError::UncapturedWireOperand(reassignable.generated_name().into()),
            );
        }
    }
}
