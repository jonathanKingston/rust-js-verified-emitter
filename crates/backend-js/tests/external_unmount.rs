//! Handbuilt Core fixture for target authorization and live JavaScript effects.
use backend_js::{
    CheckedExternalTargets, CheckedOwnedRecordImport, HostImport, LoweringError, lower_unit,
    lower_unit_with_external_targets, lower_unit_with_host_imports,
};
use core_ir::*;
use js_tooling::{GeneratedModule, analyse_module};
use std::{
    io::Write,
    process::{Command, Stdio},
};

const ROOT: FunctionId = FunctionId(0);
const APP: RecordId = RecordId(0);
const LISTENER: RecordId = RecordId(1);
const MODEL: RecordId = RecordId(2);
const ITEM: RecordId = RecordId(3);
const RW: RecordAccess = RecordAccess::ReadWrite;
const RO: RecordAccess = RecordAccess::ReadOnly;
const U32: Type = Type::UInt(UInt::U32);
const EFFECT_IDS: [HostCapabilityId; 5] = [
    HostCapabilityId(0),
    HostCapabilityId(1),
    HostCapabilityId(2),
    HostCapabilityId(3),
    HostCapabilityId(4),
];
const SINK: HostCapabilityId = HostCapabilityId(5);

fn host(result: usize, effect: usize, arg: usize) -> Instruction {
    Instruction {
        result: ValueId(result),
        operation: Operation::HostCall {
            capability: EFFECT_IDS[effect],
            arguments: vec![ValueId(arg)],
        },
    }
}

fn layout(fields: &[(&str, Type)]) -> RecordLayout {
    RecordLayout {
        fields: fields
            .iter()
            .map(|&(name, ty)| RecordField {
                name: name.into(),
                ty,
            })
            .collect(),
    }
}

fn unit_with_item_id(ty: Type) -> CompilationUnit {
    external_unit(ty, false)
}

fn external_unit(ty: Type, private_callee: bool) -> CompilationUnit {
    let record = |record, access| Type::External(ExternalType::Record { record, access });
    let vector = |access| {
        Type::External(ExternalType::Vector {
            element: LISTENER,
            access,
        })
    };
    let root = record(APP, RW);
    let edge = |target, arguments| Edge {
        target: BlockId(target),
        arguments,
    };
    let function = Function {
        parameters: vec![root],
        result: Type::Unit,
        blocks: vec![
            Block {
                parameters: vec![(ValueId(0), root)],
                instructions: vec![host(1, 0, 0), host(2, 1, 1)],
                terminator: Terminator::Branch {
                    condition: ValueId(2),
                    yes: edge(1, vec![ValueId(0)]),
                    no: edge(2, vec![]),
                },
            },
            Block {
                parameters: vec![(ValueId(3), root)],
                instructions: vec![host(4, 2, 3), host(5, 3, 4), host(6, 4, 5)],
                terminator: Terminator::Jump(edge(0, vec![ValueId(3)])),
            },
            Block {
                parameters: vec![],
                instructions: vec![Instruction {
                    result: ValueId(7),
                    operation: Operation::Literal(Value::Unit),
                }],
                terminator: Terminator::Return(ValueId(7)),
            },
        ],
    };
    let capture = |access| ExternalEffect::CaptureVector {
        record: APP,
        field: 2,
        access,
    };
    let effects = [
        capture(RO),
        ExternalEffect::LengthPositive { element: LISTENER },
        capture(RW),
        ExternalEffect::RemoveFirst { element: LISTENER },
        ExternalEffect::CallU32Field {
            record: LISTENER,
            field: 0,
            checked_host: SINK,
        },
    ];
    let hosts = [
        ("capture_read", root, vector(RO)),
        ("nonempty", vector(RO), Type::Bool),
        ("capture_write", root, vector(RW)),
        ("remove_first", vector(RW), record(LISTENER, RO)),
        ("forward_raw", record(LISTENER, RO), Type::Unit),
        ("checked_host", U32, Type::Unit),
    ]
    .into_iter()
    .map(|(name, parameter, result)| HostCapability {
        name: name.into(),
        parameters: vec![parameter],
        result,
    })
    .collect();
    let mut functions = vec![function];
    if private_callee {
        functions.insert(
            0,
            Function {
                parameters: vec![root, U32, U32],
                result: Type::Unit,
                blocks: vec![Block {
                    parameters: vec![(ValueId(0), root), (ValueId(1), U32), (ValueId(2), U32)],
                    instructions: vec![Instruction {
                        result: ValueId(3),
                        operation: Operation::Call {
                            function: FunctionId(1),
                            arguments: vec![ValueId(0)],
                        },
                    }],
                    terminator: Terminator::Return(ValueId(3)),
                }],
            },
        );
    }
    CompilationUnit::validate_with_external_hosts(
        functions,
        vec![Export {
            name: "unmount".into(),
            function: ROOT,
        }],
        PointerWidth::Bits64,
        vec![
            layout(&[
                ("model", Type::Record(MODEL)),
                (
                    "editing",
                    Type::Option(core_ir::OptionPayload::UInt(core_ir::UInt::U32)),
                ),
                ("listeners", Type::Vector(VectorElement::Record(LISTENER))),
            ]),
            layout(&[("raw", U32)]),
            layout(&[
                ("tasks", Type::Vector(VectorElement::Record(ITEM))),
                ("next_id", U32),
                ("filter", Type::Enum(EnumId(0))),
            ]),
            layout(&[("id", ty), ("done", Type::Bool), ("title", Type::String)]),
        ],
        vec![EnumLayout {
            discriminants: vec![0, 1, 2],
        }],
        hosts,
        ExternalAbi {
            roots: vec![ROOT],
            capabilities: EFFECT_IDS
                .into_iter()
                .zip(effects)
                .map(|(id, effect)| ExternalCapability { id, effect })
                .collect(),
        },
    )
    .unwrap()
}

fn targets() -> CheckedExternalTargets<'static> {
    CheckedExternalTargets {
        roots: &[ROOT],
        effects: &EFFECT_IDS,
    }
}

fn sink(capability: HostCapabilityId) -> HostImport<'static> {
    HostImport {
        capability,
        specifier: "./dom-checked.mjs",
        exported_name: "dom_unlisten",
    }
}

fn module() -> GeneratedModule {
    lower_unit_with_external_targets(&unit_with_item_id(U32), &[sink(SINK)], &[], None, targets())
        .unwrap()
}

#[test]
fn only_exact_root_effect_and_checked_host_authorizations_lower() {
    let unit = unit_with_item_id(U32);
    assert_eq!(
        lower_unit(&unit).unwrap_err(),
        LoweringError::UnsupportedSignature
    );
    assert_eq!(
        lower_unit_with_host_imports(&unit, &[sink(SINK)]).unwrap_err(),
        LoweringError::UnsupportedSignature
    );
    for mapping in [
        CheckedExternalTargets {
            roots: &[],
            effects: &EFFECT_IDS,
        },
        CheckedExternalTargets {
            roots: &[ROOT, ROOT],
            effects: &EFFECT_IDS,
        },
        CheckedExternalTargets {
            roots: &[FunctionId(1)],
            effects: &EFFECT_IDS,
        },
        CheckedExternalTargets {
            roots: &[ROOT],
            effects: &EFFECT_IDS[..4],
        },
        CheckedExternalTargets {
            roots: &[ROOT],
            effects: &[SINK, SINK, SINK, SINK, SINK],
        },
    ] {
        assert_eq!(
            lower_unit_with_external_targets(&unit, &[sink(SINK)], &[], None, mapping).unwrap_err(),
            LoweringError::InvalidExternalTargets
        );
    }
    for imports in [vec![], vec![sink(SINK), sink(SINK)]] {
        assert_eq!(
            lower_unit_with_external_targets(&unit, &imports, &[], None, targets()).unwrap_err(),
            LoweringError::InvalidHostImport(SINK)
        );
    }
    assert_eq!(
        lower_unit_with_external_targets(&unit, &[sink(EFFECT_IDS[0])], &[], None, targets())
            .unwrap_err(),
        LoweringError::UnsupportedHostSignature(EFFECT_IDS[0])
    );
    let owned = CheckedOwnedRecordImport {
        capability: SINK,
        specifier: "./dom-checked.mjs",
        exported_name: "dom_unlisten",
    };
    assert_eq!(
        lower_unit_with_external_targets(&unit, &[], &[owned], None, targets()).unwrap_err(),
        LoweringError::UnsupportedHostSignature(SINK)
    );
    assert_eq!(
        lower_unit_with_external_targets(
            &unit_with_item_id(Type::UInt(UInt::U8)),
            &[sink(SINK)],
            &[],
            None,
            targets()
        )
        .unwrap_err(),
        LoweringError::UnsupportedSignature
    );
}

#[test]
fn output_is_deterministic_hygienic_and_contains_only_the_registered_operations() {
    let generated = module();
    let source = generated.source();
    assert_eq!(source, module().source());
    assert_eq!(&analyse_module(source).unwrap(), generated.scopes());
    assert_eq!(
        generated.scopes().unresolved,
        [
            "Array",
            "Error",
            "Number",
            "Object",
            "RangeError",
            "TypeError"
        ]
    );
    assert_eq!(source.matches("from \"./dom-checked.mjs\"").count(), 1);
    assert_eq!(source.matches(".splice(").count(), 1);
    assert!(source.find(".splice(").unwrap() < source.rfind(r#"["raw"]"#).unwrap());
}

#[test]
fn live_captures_comparisons_splice_and_checked_host_preserve_order_and_exceptions() {
    let script = r#"
import assert from 'node:assert/strict';
import {mkdtemp, rm, writeFile} from 'node:fs/promises';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
let source = '';
for await (const chunk of process.stdin) source += chunk;
const folder = await mkdtemp(join(tmpdir(), 'external-target-'));
try {
    const checked = join(folder, 'dom-checked.mjs');
    const subject = join(folder, 'fixture.mjs');
    await writeFile(subject, source);
    await writeFile(checked, `
export const calls = [];
export let failure;
export const failWith = error => failure = error;
export function dom_unlisten(raw) {
    if (!Number.isInteger(raw) || raw < 0 || raw > 0xffffffff) {
        throw new TypeError('Invalid DOM boundary value: expected u32');
    }
    calls.push(raw);
    if (failure) throw failure;
}`);
    const {unmount} = await import(pathToFileURL(subject));
    const host = await import(pathToFileURL(checked));
    const app = listeners => ({model: {tasks:[], next_id:1, filter:0}, editing:null, listeners});
    const invalid = error => error.constructor === TypeError && error.message === 'Invalid Rust value';
    assert.throws(() => unmount(null), invalid);
    assert.throws(() => unmount({...app([]), editing: {value:'7'}}), invalid);
    assert.throws(() => unmount({...app([]), model:{tasks:[], next_id:1, filter:7}}), invalid);
    const malformed = app([]);
    malformed.model.tasks.push({id:1, done:false, title:'\ud800'});
    assert.throws(() => unmount(malformed), invalid);
    const guardError = new Error('before guard');
    const guard = app([]);
    Object.defineProperty(guard,'listeners',{get(){throw guardError;}});
    assert.throws(() => unmount(guard), error => error === guardError);

    const remaining = {raw:2};
    const late = new RangeError('late raw');
    const listeners = [];
    const otherRoot = app(listeners);
    const trace = [];
    const removed = {get raw(){
        const stillPresent = listeners.includes(removed);
        trace.push(stillPresent ? 'guard.raw' : 'removed.raw');
        if (!stillPresent) throw late;
        return 9;
    }};
    listeners.push(removed, remaining);
    assert.throws(() => unmount(app(listeners)), error => error === late);
    assert.deepEqual(trace.splice(0), ['guard.raw','guard.raw','guard.raw','removed.raw']);
    assert.equal(otherRoot.listeners, listeners);
    assert.deepEqual(otherRoot.listeners, [remaining]);
    assert.deepEqual(host.calls, []);
    assert.equal(unmount(otherRoot), undefined);
    assert.deepEqual(listeners, []);
    assert.deepEqual(host.calls.splice(0), [2]);

    const hasLength = label => ({[Symbol.toPrimitive](hint){
        trace.push(label + '.' + hint);
        return label === 'header' ? '1' : NaN;
    }});
    const value = {get raw(){trace.push('raw');return -0;}};
    const backing = [value];
    const header = {get length(){trace.push('header.length');return hasLength('header');}};
    const captured = {get length(){trace.push('captured.length');return hasLength('captured');},
        get splice() {
            trace.push('splice get');
            return function(index, count) {
                trace.push('splice call');
                assert.equal(this, captured);
                assert.ok(Object.is(index, 0));
                assert.equal(count, 1);
                backing.splice(index, count);
                return {get 0(){trace.push('result[0]');return value;}};
            };
        }
    };
    const rotating = app([]);
    let captures = 0;
    Object.defineProperty(rotating,'listeners',{get(){
        trace.push('app.listeners');
        return [[], header, captured, []][captures++];
    }});
    assert.equal(unmount(rotating), undefined);
    assert.deepEqual(trace.splice(0), [
        'app.listeners','app.listeners','header.length','header.number',
        'app.listeners','captured.length','captured.number','splice get','splice call','result[0]',
        'raw','app.listeners',
    ]);
    assert.deepEqual(backing, []);
    assert.equal(host.calls.length, 1);
    assert.ok(Object.is(host.calls.pop(), -0));

    const short = app([]);
    captures = 0;
    Object.defineProperty(short,'listeners',{get(){
        return [[], header, {length:0, get splice(){throw new Error('no lookup');}}][captures++];
    }});
    assert.throws(() => unmount(short), error => error.constructor === Error && error.message === 'Rust panic');
    assert.equal(captures, 3);

    let coercions = 0;
    const scalar = {[Symbol.toPrimitive](){coercions++;return 7;}};
    let rawReads = 0;
    const invalidLate = [{get raw(){return ++rawReads <= 3 ? 4 : scalar;}}, remaining];
    assert.throws(() => unmount(app(invalidLate)),
        error => error.constructor === TypeError && error.message === 'Invalid DOM boundary value: expected u32');
    assert.equal(coercions, 0);
    assert.deepEqual(invalidLate, [remaining]);

    const hostError = {};
    host.failWith(hostError);
    const hostFailure = [{raw:7}, remaining];
    assert.throws(() => unmount(app(hostFailure)), error => error === hostError);
    assert.deepEqual(hostFailure, [remaining]);
    assert.deepEqual(host.calls, [7]);
} finally {
    await rm(folder, {force:true, recursive:true});
}
"#;
    let mut child = Command::new("node")
        .args(["--input-type=module", "-e", script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(module().source().as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn checked_objects_and_scalar_arguments_are_validated_before_private_calls() {
    let mut host = sink(SINK);
    host.specifier = "data:text/javascript,export function dom_unlisten() {}";
    let output =
        lower_unit_with_external_targets(&external_unit(U32, true), &[host], &[], None, targets())
            .unwrap();
    let controls = r#"
        import assert from 'node:assert/strict';
        let source = '';
        for await (const chunk of process.stdin) source += chunk;
        const module = await import('data:text/javascript,' + encodeURIComponent(source));
        assert.deepEqual(Object.keys(module), ['unmount']);
        const listeners = [{raw: 26}];
        const app = {model: {tasks: [], next_id: 1, filter: 0}, editing: null, listeners};
        const guardError = new Error('structural guard first');
        assert.throws(() => module.unmount({get model(){throw guardError;}}, -1, -1),
            error => error === guardError);
        for (const scalar of [[-1, 0], [0, 0x100000000], [0, '1']]) {
            assert.throws(() => module.unmount(app, ...scalar),
                {name: 'RangeError', message: 'Expected a Rust u32'});
            assert.deepEqual(listeners, [{raw: 26}]);
        }
        assert.equal(module.unmount(app, -0, 0xffffffff), undefined);
        assert.deepEqual(listeners, []);
    "#;
    let mut node = Command::new("node")
        .args(["--input-type=module", "--eval", controls])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    node.stdin
        .take()
        .unwrap()
        .write_all(output.source().as_bytes())
        .unwrap();
    assert!(node.wait().unwrap().success());
}

#[test]
fn checked_nonzero_removal_observes_original_splice_result_and_errors() {
    const CAPTURE: HostCapabilityId = HostCapabilityId(0);
    const REMOVE: HostCapabilityId = HostCapabilityId(1);
    const FORWARD: HostCapabilityId = HostCapabilityId(2);
    const CONSUMER: HostCapabilityId = HostCapabilityId(3);
    let root = Type::External(ExternalType::Record {
        record: APP,
        access: RW,
    });
    let vector = Type::External(ExternalType::Vector {
        element: LISTENER,
        access: RW,
    });
    let element = Type::External(ExternalType::Record {
        record: LISTENER,
        access: RO,
    });
    let effect = |result, capability, arguments: &[usize]| Instruction {
        result: ValueId(result),
        operation: Operation::HostCall {
            capability,
            arguments: arguments.iter().copied().map(ValueId).collect(),
        },
    };
    let body = Function {
        parameters: vec![root, U32],
        result: Type::Unit,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), root), (ValueId(1), U32)],
            instructions: vec![
                effect(2, CAPTURE, &[0]),
                effect(3, REMOVE, &[2, 1]),
                effect(4, FORWARD, &[3]),
            ],
            terminator: Terminator::Return(ValueId(4)),
        }],
    };
    let hosts = [
        ("capture", vec![root], vector),
        ("remove_at", vec![vector, U32], element),
        ("forward", vec![element], Type::Unit),
        ("consumer", vec![U32], Type::Unit),
    ]
    .map(|(name, parameters, result)| HostCapability {
        name: name.into(),
        parameters,
        result,
    });
    let effects = [CAPTURE, REMOVE, FORWARD];
    let abi = ExternalAbi {
        roots: vec![ROOT],
        capabilities: effects
            .into_iter()
            .zip([
                ExternalEffect::CaptureVector {
                    record: APP,
                    field: 0,
                    access: RW,
                },
                ExternalEffect::RemoveU32At { element: LISTENER },
                ExternalEffect::CallU32Field {
                    record: LISTENER,
                    field: 0,
                    checked_host: CONSUMER,
                },
            ])
            .map(|(id, effect)| ExternalCapability { id, effect })
            .collect(),
    };
    let unit = CompilationUnit::validate_with_external_hosts(
        vec![body],
        vec![Export {
            name: "remove_at".into(),
            function: ROOT,
        }],
        PointerWidth::Bits64,
        vec![
            layout(&[("items", Type::Vector(VectorElement::Record(LISTENER)))]),
            layout(&[("raw", U32)]),
        ],
        vec![],
        hosts.into(),
        abi,
    )
    .unwrap();
    let module = lower_unit_with_external_targets(
        &unit,
        &[HostImport {
            capability: CONSUMER,
            specifier: "data:text/javascript,export function sink(value){globalThis.sink(value)}",
            exported_name: "sink",
        }],
        &[],
        None,
        CheckedExternalTargets {
            roots: &[ROOT],
            effects: &effects,
        },
    )
    .unwrap();
    let script = r#"
        import assert from 'node:assert/strict';
        let source = '';
        for await (const chunk of process.stdin) source += chunk;
        const {remove_at: remove} = await import('data:text/javascript,' + encodeURIComponent(source));
        const items = [{raw:1},{raw:2},{raw:3}];
        let seen;
        globalThis.sink = value => {seen = value;};
        remove({items}, 1);
        assert.deepEqual(items, [{raw:1},{raw:3}]);
        assert.equal(seen, 2);
        const sentinel = new Error('splice result failure');
        const trace = [];
        const app = { get items() {
            if (trace.length === 0) {trace.push('guard'); return [];}
            trace.push('capture');
            return {
                get length() {trace.push('length'); return 2;},
                get splice() {trace.push('method'); return function(index, count) {
                    trace.push([index, count]);
                    return {get 0() {trace.push('result'); throw sentinel;}};
                };},
            };
        }};
        assert.throws(() => remove(app, 1), error => error === sentinel);
        assert.deepEqual(trace.splice(0), ['guard','capture','length','method',[1,1],'result']);
        assert.throws(() => remove(app, 2), {message:'Rust panic'});
        assert.deepEqual(trace, ['guard','capture','length']);
    "#;
    let mut child = Command::new("node")
        .args(["--input-type=module", "--eval", script])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(module.source().as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
}
