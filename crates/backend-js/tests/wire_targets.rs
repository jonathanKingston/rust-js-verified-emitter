//! Scoped target fixtures, not Rust/LLBC wire admission or application parity.
use backend_js::{
    CheckedWireImport, HostImport, LoweringError, WireFieldTarget, lower_unit_with_host_imports,
    lower_unit_with_wire_targets,
};
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
    sync::Arc,
};
const UINT: Type = Type::UInt(UInt::U32);
const RECORD: RecordId = RecordId(0);
fn instruction(result: usize, operation: Operation) -> Instruction {
    Instruction {
        result: ValueId(result),
        operation,
    }
}
fn edge(target: usize) -> Edge {
    Edge {
        target: BlockId(target),
        arguments: vec![],
    }
}
fn unit(backwards: bool) -> CompilationUnit {
    let some = Block {
        parameters: vec![(ValueId(2), Type::WireRecord(RECORD))],
        instructions: vec![
            instruction(
                3,
                Operation::HostCall {
                    capability: HostCapabilityId(1),
                    arguments: vec![ValueId(2)],
                },
            ),
            instruction(
                4,
                Operation::HostCall {
                    capability: HostCapabilityId(1),
                    arguments: vec![ValueId(2)],
                },
            ),
        ],
        terminator: Terminator::Return(ValueId(4)),
    };
    let matcher = Block {
        parameters: vec![(ValueId(5), Type::OptionalWireRecord(RECORD))],
        instructions: vec![],
        terminator: Terminator::MatchOptionalRecord {
            option: ValueId(5),
            some: edge(if backwards { 1 } else { 2 }),
            none: edge(3),
        },
    };
    let mut blocks = vec![Block {
        parameters: vec![],
        instructions: vec![
            instruction(0, Operation::Literal(Value::Str(Arc::from("saved")))),
            instruction(
                1,
                Operation::HostCall {
                    capability: HostCapabilityId(0),
                    arguments: vec![ValueId(0)],
                },
            ),
        ],
        terminator: Terminator::Jump(Edge {
            target: BlockId(if backwards { 2 } else { 1 }),
            arguments: vec![ValueId(1)],
        }),
    }];
    blocks.extend(if backwards {
        [some, matcher]
    } else {
        [matcher, some]
    });
    blocks.push(Block {
        parameters: vec![],
        instructions: vec![instruction(
            6,
            Operation::Literal(Value::UInt {
                ty: UInt::U32,
                value: 0,
            }),
        )],
        terminator: Terminator::Return(ValueId(6)),
    });
    CompilationUnit::validate_with_hosts(
        vec![Function {
            parameters: vec![],
            result: UINT,
            blocks,
        }],
        vec![Export {
            name: "read".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        vec![RecordLayout {
            fields: vec![
                RecordField {
                    name: "version".into(),
                    ty: UINT,
                },
                RecordField {
                    name: "next_id".into(),
                    ty: UINT,
                },
                RecordField {
                    name: "flag".into(),
                    ty: Type::Bool,
                },
            ],
        }],
        vec![],
        vec![
            HostCapability {
                name: "open".into(),
                parameters: vec![Type::Str],
                result: Type::OptionalWireRecord(RECORD),
            },
            HostCapability {
                name: "read_version".into(),
                parameters: vec![Type::WireRecord(RECORD)],
                result: UINT,
            },
            HostCapability {
                name: "unused_flag".into(),
                parameters: vec![Type::WireRecord(RECORD)],
                result: Type::Bool,
            },
        ],
    )
    .unwrap()
}
fn producer(specifier: &str) -> CheckedWireImport<'_> {
    CheckedWireImport {
        capability: HostCapabilityId(0),
        specifier,
        exported_name: "open",
    }
}
fn field(index: usize) -> WireFieldTarget {
    WireFieldTarget {
        capability: HostCapabilityId(1),
        field: index,
    }
}
fn data(source: &str) -> String {
    use std::fmt::Write;
    let mut s = String::from("data:text/javascript,");
    for b in source.bytes() {
        write!(&mut s, "%{b:02X}").unwrap();
    }
    s
}
fn node(source: &str, script: &str) {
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
        .write_all(source.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(out.stderr.is_empty());
}
#[test]
fn exact_null_and_ordered_reads_keep_payload_and_exception_identity_in_both_routes() {
    let spec = data("export function open(key){events.push(['open',key]);return currentWire;}");
    for backwards in [false, true] {
        let generated =
            lower_unit_with_wire_targets(&unit(backwards), &[], &[producer(&spec)], &[field(0)])
                .unwrap();
        node(
            generated.source(),
            r#"
import assert from 'node:assert/strict';let src='';for await(const c of process.stdin)src+=c;
globalThis.events=[];globalThis.currentWire=null;const {read}=await import('data:text/javascript,'+encodeURIComponent(src));
assert.equal(read(),0);assert.deepEqual(events,[['open','saved']]);
let payloadReads=0,versionReads=0;const payload={get version(){events.push('version');versionReads++;currentWire.value={version:99};return versionReads===1?3:7;}};
currentWire={get value(){payloadReads++;events.push('value');return payload;},set value(v){events.push('replace');}};
assert.equal(read(),7);assert.equal(payloadReads,1);assert.equal(versionReads,2);
assert.deepEqual(events.slice(1),[['open','saved'],'value','version','replace','version','replace']);
for(const error of [new TypeError('getter'),new RangeError('getter'),new Error('getter')]){
 let later=0;currentWire={value:{get version(){later++;throw error;}}};assert.throws(()=>read(),e=>e===error);assert.equal(later,1);
 currentWire={get value(){throw error;}};assert.throws(()=>read(),e=>e===error);
}
// Neither undefined nor a missing wrapper payload is silently converted to None.
for(const wire of [undefined,{},false,0]){currentWire=wire;assert.throws(()=>read(),TypeError);}
"#,
        );
    }
}
#[test]
fn mappings_are_explicit_indexed_and_signature_checked_even_when_unused() {
    let u = unit(false);
    let p = producer("./authorized-checked.mjs");
    assert!(matches!(
        lower_unit_with_host_imports(
            &u,
            &[HostImport {
                capability: p.capability,
                specifier: p.specifier,
                exported_name: p.exported_name
            }]
        ),
        Err(LoweringError::UnsupportedHostSignature(HostCapabilityId(0)))
    ));
    assert!(matches!(
        lower_unit_with_wire_targets(&u, &[], &[producer("./checked.mjs")], &[field(3)]),
        Err(LoweringError::InvalidWireField(HostCapabilityId(1)))
    ));
    assert!(matches!(
        lower_unit_with_wire_targets(&u, &[], &[producer("./checked.mjs")], &[field(0), field(0)]),
        Err(LoweringError::InvalidHostImport(HostCapabilityId(1)))
    ));
    assert!(matches!(
        lower_unit_with_wire_targets(
            &u,
            &[],
            &[producer("./checked.mjs"), producer("./other.mjs")],
            &[field(0)]
        ),
        Err(LoweringError::InvalidHostImport(HostCapabilityId(0)))
    ));
    assert!(matches!(
        lower_unit_with_wire_targets(
            &u,
            &[],
            &[producer("./checked.mjs")],
            &[WireFieldTarget {
                capability: HostCapabilityId(99),
                field: 0
            }]
        ),
        Err(LoweringError::InvalidHostImport(HostCapabilityId(99)))
    ));
    assert!(matches!(
        lower_unit_with_wire_targets(
            &u,
            &[],
            &[producer("./checked.mjs")],
            &[WireFieldTarget {
                capability: HostCapabilityId(0),
                field: 0
            }]
        ),
        Err(LoweringError::InvalidHostImport(HostCapabilityId(0)))
    ));
    assert!(matches!(
        lower_unit_with_wire_targets(
            &u,
            &[],
            &[],
            &[WireFieldTarget {
                capability: HostCapabilityId(0),
                field: 0
            }]
        ),
        Err(LoweringError::UnsupportedHostSignature(HostCapabilityId(0)))
    ));
    assert!(matches!(
        lower_unit_with_wire_targets(
            &u,
            &[],
            &[CheckedWireImport {
                capability: HostCapabilityId(1),
                specifier: "./checked.mjs",
                exported_name: "read"
            }],
            &[]
        ),
        Err(LoweringError::UnsupportedHostSignature(HostCapabilityId(1)))
    ));
    assert!(matches!(
        lower_unit_with_wire_targets(&u, &[], &[], &[field(0)]),
        Err(LoweringError::UnsupportedOperation(ValueId(1)))
    ));
    assert!(matches!(
        lower_unit_with_wire_targets(&u, &[], &[producer("./checked.mjs")], &[field(2)]),
        Err(LoweringError::UnsupportedHostSignature(HostCapabilityId(1)))
    ));
    // Unused configuration still cannot claim a field with a different type.
    assert!(matches!(
        lower_unit_with_wire_targets(
            &u,
            &[],
            &[producer("./checked.mjs")],
            &[
                field(0),
                WireFieldTarget {
                    capability: HostCapabilityId(2),
                    field: 0
                }
            ]
        ),
        Err(LoweringError::UnsupportedHostSignature(HostCapabilityId(2)))
    ));
    // Layout index, rather than an independent string, chooses the observation.
    let spec = data("export function open(){return {value:{version:1,next_id:42}};}");
    let out = lower_unit_with_wire_targets(&u, &[], &[producer(&spec)], &[field(1)]).unwrap();
    node(
        out.source(),
        "let s='';for await(const c of process.stdin)s+=c;const m=await import('data:text/javascript,'+encodeURIComponent(s));if(m.read()!==42)throw Error('wrong field');",
    );
}

fn vector_unit() -> CompilationUnit {
    let child = RecordId(1);
    let capability = |name: &str, parameters, result| HostCapability {
        name: name.into(),
        parameters,
        result,
    };
    CompilationUnit::validate_with_hosts(
        vec![Function {
            parameters: vec![Type::UInt(UInt::Usize)],
            result: UINT,
            blocks: vec![
                Block {
                    parameters: vec![(ValueId(0), Type::UInt(UInt::Usize))],
                    instructions: vec![instruction(
                        1,
                        Operation::HostCall {
                            capability: HostCapabilityId(0),
                            arguments: vec![],
                        },
                    )],
                    terminator: Terminator::MatchOptionalRecord {
                        option: ValueId(1),
                        some: Edge {
                            target: BlockId(1),
                            arguments: vec![ValueId(0)],
                        },
                        none: edge(2),
                    },
                },
                Block {
                    parameters: vec![
                        (ValueId(2), Type::WireRecord(RECORD)),
                        (ValueId(3), Type::UInt(UInt::Usize)),
                    ],
                    instructions: vec![
                        instruction(
                            4,
                            Operation::HostCall {
                                capability: HostCapabilityId(1),
                                arguments: vec![ValueId(2)],
                            },
                        ),
                        instruction(5, Operation::WireVectorLength(ValueId(4))),
                        instruction(
                            6,
                            Operation::WireVectorIndex {
                                vector: ValueId(4),
                                index: ValueId(3),
                            },
                        ),
                        instruction(
                            7,
                            Operation::HostCall {
                                capability: HostCapabilityId(2),
                                arguments: vec![ValueId(6)],
                            },
                        ),
                    ],
                    terminator: Terminator::Return(ValueId(7)),
                },
                Block {
                    parameters: vec![],
                    instructions: vec![instruction(
                        8,
                        Operation::Literal(Value::UInt {
                            ty: UInt::U32,
                            value: 0,
                        }),
                    )],
                    terminator: Terminator::Return(ValueId(8)),
                },
            ],
        }],
        vec![Export {
            name: "read".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        vec![
            RecordLayout {
                fields: vec![RecordField {
                    name: "items".into(),
                    ty: Type::Vector(VectorElement::Record(child)),
                }],
            },
            RecordLayout {
                fields: vec![RecordField {
                    name: "id".into(),
                    ty: UINT,
                }],
            },
        ],
        vec![],
        vec![
            capability("open", vec![], Type::OptionalWireRecord(RECORD)),
            capability(
                "items",
                vec![Type::WireRecord(RECORD)],
                Type::WireVector(child),
            ),
            capability("id", vec![Type::WireRecord(child)], UINT),
        ],
    )
    .unwrap()
}

#[test]
fn vector_observations_use_fresh_length_and_the_original_checked_index() {
    let imports = data("export function open(){return currentWire;}");
    let fields = [
        field(0),
        WireFieldTarget {
            capability: HostCapabilityId(2),
            field: 0,
        },
    ];
    let output =
        lower_unit_with_wire_targets(&vector_unit(), &[], &[producer(&imports)], &fields).unwrap();
    node(
        output.source(),
        r#"
import assert from 'node:assert/strict';
let source = '';
for await (const part of process.stdin) source += part;
globalThis.currentWire = null;
const {read} = await import('data:text/javascript,' + encodeURIComponent(source));
assert.equal(read(0), 0);
currentWire = {value: {items: [{id: 1}, {id: 2}]}};
assert.equal(read(1), 2);
assert.throws(() => read(2), {name: 'Error', message: 'Rust panic'});

const trace = [];
const item = {get id() { trace.push('id'); return 7; }};
const payload = {get items() { trace.push('items'); return vector; }};
let lengths = [];
let elementFailure;
let vector = new Proxy([], {
    get(_target, key) {
        trace.push(key);
        if (key === 'length') {
            const result = lengths.shift();
            if (result instanceof Error) throw result;
            return result;
        }
        if (elementFailure) throw elementFailure;
        return item;
    },
});
currentWire = {get value() { trace.push('value'); return payload; }};
lengths = [1, 0];
assert.throws(() => read(0), {name: 'Error', message: 'Rust panic'});
assert.deepEqual(trace.splice(0), ['value', 'items', 'length', 'length']);
lengths = [0, 9007199254740994];
assert.equal(read(9007199254740993n), 7);
assert.deepEqual(trace.splice(0), ['value', 'items', 'length', 'length', '9007199254740993', 'id']);
lengths = [2, 2];
assert.throws(() => read(0xffffffffffffffffn), {name: 'Error', message: 'Rust panic'});
assert.deepEqual(trace.splice(0), ['value', 'items', 'length', 'length']);

const lengthFailure = new TypeError('length observation');
lengths = [1, lengthFailure];
assert.throws(() => read(0), error => error === lengthFailure);
assert.deepEqual(trace.splice(0), ['value', 'items', 'length', 'length']);
elementFailure = new RangeError('index observation');
lengths = [1, 1];
assert.throws(() => read(0), error => error === elementFailure);
assert.deepEqual(trace, ['value', 'items', 'length', 'length', '0']);
"#,
    );
}
