use backend_js::{CheckedExternalTargets, lower_unit_with_external_targets};
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};

const ID: RecordId = RecordId(0);
const ROOT: FunctionId = FunctionId(0);
const WORD: Type = Type::UInt(UInt::U32);
const EXTERNAL: Type = Type::External(ExternalType::Record {
    record: ID,
    access: RecordAccess::ReadWrite,
});
const RAW: Type = Type::External(ExternalType::U32Observation {
    record: ID,
    field: 0,
});
const ITEM: RecordId = RecordId(1);
const VECTOR: Type = Type::External(ExternalType::Vector {
    element: ITEM,
    access: RecordAccess::ReadWrite,
});
const EFFECTS: [HostCapabilityId; 6] = [
    HostCapabilityId(0),
    HostCapabilityId(1),
    HostCapabilityId(2),
    HostCapabilityId(3),
    HostCapabilityId(4),
    HostCapabilityId(5),
];

fn call(result: usize, effect: usize, arguments: &[usize]) -> Instruction {
    Instruction {
        result: ValueId(result),
        operation: Operation::HostCall {
            capability: EFFECTS[effect],
            arguments: arguments.iter().copied().map(ValueId).collect(),
        },
    }
}

fn unit(arithmetic: Option<Operation>) -> Result<CompilationUnit, UnitError> {
    let function = Function {
        parameters: vec![EXTERNAL, WORD, WORD],
        result: Type::Unit,
        blocks: vec![
            Block {
                parameters: vec![
                    (ValueId(0), EXTERNAL),
                    (ValueId(1), WORD),
                    (ValueId(2), WORD),
                ],
                instructions: vec![call(3, 0, &[0]), call(4, 1, &[3, 1])],
                terminator: Terminator::Branch {
                    condition: ValueId(4),
                    yes: Edge {
                        target: BlockId(1),
                        arguments: vec![],
                    },
                    no: Edge {
                        target: BlockId(2),
                        arguments: vec![ValueId(0), ValueId(2)],
                    },
                },
            },
            Block {
                parameters: vec![],
                instructions: vec![Instruction {
                    result: ValueId(5),
                    operation: Operation::Literal(Value::Unit),
                }],
                terminator: Terminator::Return(ValueId(5)),
            },
            Block {
                parameters: vec![(ValueId(6), EXTERNAL), (ValueId(7), WORD)],
                instructions: vec![
                    call(8, 0, &[6]),
                    call(9, 4, &[6]),
                    call(10, 5, &[9, 8]),
                    call(11, 0, &[6]),
                    arithmetic.map_or_else(
                        || call(12, 2, &[11, 7]),
                        |operation| Instruction {
                            result: ValueId(12),
                            operation,
                        },
                    ),
                    call(13, 3, &[6, 12]),
                ],
                terminator: Terminator::Return(ValueId(13)),
            },
        ],
    };
    let read = ExternalEffect::ReadU32Field {
        record: ID,
        field: 0,
        access: RecordAccess::ReadWrite,
    };
    let equal = ExternalEffect::EqualsU32 {
        record: ID,
        field: 0,
    };
    let add = ExternalEffect::CheckedAddU32 {
        record: ID,
        field: 0,
    };
    let write = ExternalEffect::WriteU32Field {
        record: ID,
        field: 0,
    };
    let capture = ExternalEffect::CaptureVector {
        record: ID,
        field: 1,
        access: RecordAccess::ReadWrite,
    };
    let append = ExternalEffect::AppendRecord { element: ITEM };
    let capabilities = [
        ("read", vec![EXTERNAL], RAW),
        ("eq", vec![RAW, WORD], Type::Bool),
        ("add", vec![RAW, WORD], RAW),
        ("store", vec![EXTERNAL, RAW], Type::Unit),
        ("capture", vec![EXTERNAL], VECTOR),
        ("append", vec![VECTOR, RAW], Type::Unit),
    ]
    .into_iter()
    .map(|(name, parameters, result)| HostCapability {
        name: name.into(),
        parameters,
        result,
    })
    .collect();
    CompilationUnit::validate_with_external_hosts(
        vec![function],
        vec![Export {
            name: "step".into(),
            function: ROOT,
        }],
        PointerWidth::Bits64,
        vec![
            RecordLayout {
                fields: vec![
                    RecordField {
                        name: "word".into(),
                        ty: WORD,
                    },
                    RecordField {
                        name: "rows".into(),
                        ty: Type::Vector(VectorElement::Record(ITEM)),
                    },
                ],
            },
            RecordLayout {
                fields: vec![RecordField {
                    name: "id".into(),
                    ty: WORD,
                }],
            },
        ],
        vec![],
        capabilities,
        ExternalAbi {
            roots: vec![ROOT],
            capabilities: EFFECTS
                .into_iter()
                .zip([read, equal, add, write, capture, append])
                .map(|(id, effect)| ExternalCapability { id, effect })
                .collect(),
        },
    )
}

#[test]
fn late_values_never_become_typed_core_scalars() {
    assert!(matches!(
        unit(Some(Operation::Cast {
            value: ValueId(8),
            target: UInt::U32
        })),
        Err(UnitError::Function {
            error: ValidationError::InvalidCast,
            ..
        })
    ));
    assert!(matches!(
        unit(Some(Operation::Copy(ValueId(8)))),
        Err(UnitError::Function {
            error: ValidationError::ExternalReferenceEscape,
            ..
        })
    ));
}

#[test]
fn javascript_preserves_late_getters_coercion_and_setter_failures() {
    let unit = unit(None).unwrap();
    let generated = lower_unit_with_external_targets(
        &unit,
        &[],
        &[],
        None,
        CheckedExternalTargets {
            roots: &[ROOT],
            effects: &EFFECTS,
        },
    )
    .unwrap();
    let node = r#"
        import assert from 'node:assert/strict';
        let source = '';
        for await (const chunk of process.stdin) source += chunk;
        const {step} = await import('data:text/javascript,' + encodeURIComponent(source));
        const maximum = 0xffffffff;
        function observe(reads, setterError, pushError) {
            const effects = [];
            let count = 0;
            const rows = [];
            Object.defineProperty(rows, 'push', {get() {
                effects.push('push lookup');
                return function(row) {
                    assert.equal(this, rows);
                    effects.push(['push', row.id]);
                    Array.prototype.push.call(this, row);
                    if (pushError) throw pushError;
                };
            }});
            const app = {
                get word() {
                    if (++count <= 3) {
                        effects.push('guard');
                        return 3;
                    }
                    effects.push('read');
                    const value = reads.shift();
                    if (value instanceof Error) throw value;
                    return value;
                },
                get rows() {
                    if (count > 3) effects.push('capture');
                    return rows;
                },
                set word(value) {
                    effects.push(['write', value]);
                    if (setterError) throw setterError;
                },
            };
            return {app, effects, rows};
        }
        const alreadyFull = observe([maximum]);
        step(alreadyFull.app, maximum, 1);
        assert.deepEqual(alreadyFull.effects, ['guard', 'guard', 'guard', 'read']);

        const rawText = observe([String(maximum), "raw-id", {
            [Symbol.toPrimitive](hint) {
                rawText.effects.push(hint);
                return '7';
            },
        }]);
        step(rawText.app, maximum, 1);
        assert.deepEqual(rawText.effects, ['guard', 'guard', 'guard',
            'read', 'read', 'capture', 'push lookup', ['push', 'raw-id'],
            'read', 'default', ['write', '71']]);
        assert.deepEqual(rawText.rows, [{id: 'raw-id'}]);
        const beforeThirdRead = ['read', 'read', 'capture', 'push lookup', ['push', 5]];

        for (const [value, expected] of [
            [maximum, {name: 'Error', message: 'Rust panic'}],
            [7n, TypeError],
        ]) {
            const rejected = observe([3, 5, value]);
            assert.throws(() => step(rejected.app, maximum, 1), expected);
            assert.deepEqual(rejected.effects.slice(3), [...beforeThirdRead, 'read']);
            assert.deepEqual(rejected.rows, [{id: 5}]);
        }

        const originalGetterError = new Error('original getter failure');
        const getter = observe([3, 5, originalGetterError]);
        assert.throws(() => step(getter.app, maximum, 1), error => error === originalGetterError);
        assert.deepEqual(getter.effects.slice(3), [...beforeThirdRead, 'read']);
        assert.deepEqual(getter.rows, [{id: 5}]);
        const originalSetterError = new RangeError('original setter failure');
        const setter = observe([3, 5, 8], originalSetterError);
        assert.throws(() => step(setter.app, maximum, 1), error => error === originalSetterError);
        assert.deepEqual(setter.effects.slice(3), [...beforeThirdRead, 'read', ['write', 9]]);
        assert.deepEqual(setter.rows, [{id: 5}]);

        const originalPushError = new TypeError('original append failure');
        const push = observe([3, 5, 8], undefined, originalPushError);
        assert.throws(() => step(push.app, maximum, 1), error => error === originalPushError);
        assert.deepEqual(push.effects.slice(3), beforeThirdRead);
        assert.deepEqual(push.rows, [{id: 5}]);
    "#;
    let mut process = Command::new("node")
        .args(["--input-type=module", "--eval", node])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    process
        .stdin
        .take()
        .unwrap()
        .write_all(generated.source().as_bytes())
        .unwrap();
    assert!(process.wait().unwrap().success());
}
