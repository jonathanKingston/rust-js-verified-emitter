//! Independent JS observations of the checked captured-array removal statement.
use js_tooling::{BuildError, Expr, GeneratedModule, ModuleBuilder, Stmt};
use std::{
    io::Write,
    process::{Command, Stdio},
};

fn module() -> GeneratedModule {
    let mut builder = ModuleBuilder::new();
    let listeners = builder.admit_schema_field("listeners");
    let raw = builder.admit_schema_field("raw");
    let mut declarations = Vec::new();
    let mut exports = Vec::new();
    for name in [
        "remove",
        "captureRemove",
        "removeThenRaw",
        "observeThenRemove",
    ] {
        let function = builder.symbol(name).unwrap();
        let input = builder.symbol("input").unwrap();
        let index = builder.symbol("index").unwrap();
        let item = builder.symbol("item").unwrap();
        let mut body = Vec::new();
        let array = if name == "captureRemove" {
            let captured = builder.symbol("captured").unwrap();
            body.push(Stmt::constant(
                &captured,
                Expr::schema_field_read(&input, &listeners),
            ));
            captured
        } else {
            input.clone()
        };
        if name == "observeThenRemove" {
            body.push(Stmt::expression(Expr::byte_slice_length(&array)));
        }
        body.push(Stmt::checked_wire_array_remove(&item, &array, &index));
        body.push(Stmt::return_(if name == "removeThenRaw" {
            Expr::schema_field_read(&item, &raw)
        } else {
            Expr::local(&item)
        }));
        declarations.push(Stmt::function(&function, vec![input, index], body));
        exports.push((name.into(), function));
    }
    builder.finish(declarations, exports).unwrap()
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
fn full_width_bounds_and_native_splice_have_distinct_bigint_failures() {
    let module = module();
    assert_eq!(module.scopes().unresolved, ["Error"]);
    run(
        module.source(),
        r#"
const first = {raw:1}, second = {raw:2};
const array = [first,second];
assert.equal(m.remove(array, 0), first);
assert.deepEqual(array, [second]);

const events = [];
const backing = [first];
const probed = new Proxy(backing, {get(target,key,receiver){
    events.push(key);
    return Reflect.get(target,key,receiver);
}});
for (const index of [1n,9007199254740993n,18446744073709551615n]) {
    assert.throws(() => m.remove(probed,index),
        e => e.constructor === Error && e.message === 'Rust panic');
    assert.deepEqual(events.splice(0), ['length']);
}
assert.throws(() => m.remove(probed,0n),
    e => e.constructor === TypeError && e.message === 'Cannot convert a BigInt value to a number');
// The second length belongs to native splice, after the explicit bounds check.
assert.deepEqual(events, ['length','splice','length']);
assert.deepEqual(backing, [first]);

let reads = 0;
const shrinking = new Proxy([first], {get(_,key){
    if (key === 'length') return [1,0][reads++];
    throw Error('failed check must stop before method lookup');
}});
assert.throws(() => m.observeThenRemove(shrinking,0),
    e => e.constructor === Error && e.message === 'Rust panic');
assert.equal(reads,2);
"#,
    );
}

#[test]
fn overridden_splice_observes_the_original_receiver_index_and_one_result_lookup() {
    run(
        module().source(),
        r#"
const trace = [];
const removed = {raw:1};
const replacement = [{raw:99}];
let selectedIndex, current, captured;
captured = new Proxy([removed], {get(target,key,receiver){
    trace.push(key);
    if (key === 'length') {current = replacement; return Reflect.get(target,key,receiver);}
    assert.equal(key,'splice');
    return function(index,count) {
        trace.push('call');
        assert.equal(this,captured);
        assert.equal(count,1);
        selectedIndex = index;
        return new Proxy([removed], {get(result,property,resultReceiver){
            trace.push('result.'+property);
            return Reflect.get(result,property,resultReceiver);
        }});
    };
}});
const holder = {get listeners(){trace.push('listeners');return current;}};
for (const index of [0n,-0]) {
    current = captured;
    assert.equal(m.captureRemove(holder,index),removed);
    assert.ok(Object.is(selectedIndex,index));
    assert.deepEqual(trace.splice(0), ['listeners','length','splice','call','result.0']);
}
assert.deepEqual(replacement, [{raw:99}]);
"#,
    );
}

#[test]
fn length_method_call_and_result_errors_keep_identity_and_any_removal() {
    run(
        module().source(),
        r#"
const first = {raw:1}, second = {raw:2};
for (const Kind of [TypeError, RangeError, Error]) {
    for (const failAt of ['length','splice','call','result.0']) {
        const marker = new Kind(failAt);
        const trace = [];
        const backing = [first,second];
        const observe = step => {trace.push(step);if (step === failAt) throw marker;};
        const array = new Proxy(backing, {get(_,key){
            observe(key);
            if (key === 'length') return backing.length;
            assert.equal(key,'splice');
            return function(index, count) {
                assert.equal(this,array);
                const removed = backing.splice(index,count);
                observe('call');
                return new Proxy(removed, {get(target,key,receiver){
                    observe('result.'+key);
                    return Reflect.get(target,key,receiver);
                }});
            };
        }});
        assert.throws(() => m.remove(array,0), error => error === marker);
        const sequence = ['length','splice','call','result.0'];
        assert.deepEqual(trace, sequence.slice(0,sequence.indexOf(failAt)+1));
        assert.deepEqual(backing, failAt === 'length' || failAt === 'splice' ? [first,second] : [second]);
    }
}
"#,
    );
}

#[test]
fn listener_removal_is_observable_before_the_removed_raw_getter_throws() {
    run(
        module().source(),
        r#"
// Mutation-only suffix of the frozen legacy unmount listener observation.
const trace = [];
const failure = new TypeError('removed listener raw');
const listeners = [];
const first = {get raw(){
    const present = listeners.includes(first);
    trace.push(present ? 'raw before removal' : 'raw after removal');
    if (!present) throw failure;
    return 1;
}};
listeners.push(first, {raw:2});
assert.throws(() => m.removeThenRaw(listeners,0), error => error === failure);
assert.deepEqual(trace, ['raw after removal']);
assert.deepEqual(listeners.map(listener => listener.raw), [2]);
"#,
    );
}

#[test]
fn removal_reuses_the_captured_operand_checks() {
    let mut builder = ModuleBuilder::new();
    let function = builder.symbol("remove").unwrap();
    let index = builder.symbol("index").unwrap();
    let array = builder.symbol("array").unwrap();
    let item = builder.symbol("item").unwrap();
    let result = builder.finish(
        vec![Stmt::function(
            &function,
            vec![index.clone()],
            vec![
                Stmt::mutable(&array, Expr::record(vec![])),
                Stmt::checked_wire_array_remove(&item, &array, &index),
            ],
        )],
        vec![],
    );
    assert_eq!(
        result.unwrap_err(),
        BuildError::UncapturedWireOperand(array.generated_name().into()),
    );
}
