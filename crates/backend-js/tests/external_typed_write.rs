use backend_js::{CheckedExternalTargets, lower_unit_with_external_targets};
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};

const ROOT: FunctionId = FunctionId(0);
const RECORD: RecordId = RecordId(0);
const FILTER: EnumId = EnumId(0);
const WORD: Type = Type::UInt(UInt::U32);
const EFFECTS: [HostCapabilityId; 2] = [HostCapabilityId(0), HostCapabilityId(1)];

fn put(id: usize, operation: Operation) -> Instruction {
    Instruction {
        result: ValueId(id),
        operation,
    }
}

fn unit(access: RecordAccess) -> Result<CompilationUnit, UnitError> {
    let writable = Type::External(ExternalType::Record {
        record: RECORD,
        access: RecordAccess::ReadWrite,
    });
    let target = Type::External(ExternalType::Record {
        record: RECORD,
        access,
    });
    let build = |first, receiver, present: Option<ValueId>| {
        let value = ValueId(first);
        let option = present.map_or(
            Operation::OptionNone(core_ir::OptionPayload::UInt(core_ir::UInt::U32)),
            Operation::OptionSome,
        );
        vec![
            put(first, option),
            put(
                first + 1,
                Operation::HostCall {
                    capability: EFFECTS[0],
                    arguments: vec![receiver, value],
                },
            ),
            put(
                first + 2,
                Operation::EnumConstruct {
                    layout: FILTER,
                    discriminant: 8,
                },
            ),
            put(
                first + 3,
                Operation::HostCall {
                    capability: EFFECTS[1],
                    arguments: vec![receiver, ValueId(first + 2)],
                },
            ),
        ]
    };
    let function = Function {
        parameters: vec![writable, WORD],
        result: Type::Unit,
        blocks: vec![
            Block {
                parameters: vec![(ValueId(0), writable), (ValueId(1), WORD)],
                instructions: vec![
                    put(
                        2,
                        Operation::Literal(Value::UInt {
                            ty: UInt::U32,
                            value: 0,
                        }),
                    ),
                    put(
                        3,
                        Operation::Compare {
                            ty: WORD,
                            op: Comparison::Equal,
                            left: ValueId(1),
                            right: ValueId(2),
                        },
                    ),
                ],
                terminator: Terminator::Branch {
                    condition: ValueId(3),
                    yes: Edge {
                        target: BlockId(1),
                        arguments: vec![ValueId(0)],
                    },
                    no: Edge {
                        target: BlockId(2),
                        arguments: vec![ValueId(0), ValueId(1)],
                    },
                },
            },
            Block {
                parameters: vec![(ValueId(4), writable)],
                instructions: build(5, ValueId(4), None),
                terminator: Terminator::Return(ValueId(8)),
            },
            Block {
                parameters: vec![(ValueId(9), writable), (ValueId(10), WORD)],
                instructions: build(11, ValueId(9), Some(ValueId(10))),
                terminator: Terminator::Return(ValueId(14)),
            },
        ],
    };
    let fields = [
        (
            0,
            (
                "editing",
                Type::Option(core_ir::OptionPayload::UInt(core_ir::UInt::U32)),
            ),
        ),
        (1, ("filter", Type::Enum(FILTER))),
    ];
    CompilationUnit::validate_with_external_hosts(
        vec![function],
        vec![Export {
            name: "apply".into(),
            function: ROOT,
        }],
        PointerWidth::Bits64,
        vec![RecordLayout {
            fields: fields
                .map(|(_, (name, ty))| RecordField {
                    name: name.into(),
                    ty,
                })
                .to_vec(),
        }],
        vec![EnumLayout {
            discriminants: vec![0, 8],
        }],
        fields
            .map(|(_, (name, ty))| HostCapability {
                name: name.into(),
                parameters: vec![target, ty],
                result: Type::Unit,
            })
            .to_vec(),
        ExternalAbi {
            roots: vec![ROOT],
            capabilities: EFFECTS
                .into_iter()
                .zip(fields)
                .map(|(id, (field, _))| ExternalCapability {
                    id,
                    effect: ExternalEffect::WriteDataField {
                        record: RECORD,
                        field,
                    },
                })
                .collect(),
        },
    )
}

#[test]
fn owned_enum_and_optional_data_write_using_the_legacy_external_shape() {
    assert!(
        matches!(unit(RecordAccess::ReadOnly), Err(UnitError::External(
        ExternalAbiError::InvalidCapability(id)
    )) if id == EFFECTS[0])
    );
    let unit = unit(RecordAccess::ReadWrite).unwrap();
    let module = lower_unit_with_external_targets(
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
    let script = r#"
        import assert from 'node:assert/strict';
        let source = '';
        for await (const chunk of process.stdin) source += chunk;
        const {apply} = await import('data:text/javascript,' + encodeURIComponent(source));
        const value = {editing: {value: 7}, filter: 0};
        apply(value, 0);
        assert.deepEqual(value, {editing: null, filter: 8});
        apply(value, 0xffffffff);
        assert.deepEqual(value, {editing: {value: 0xffffffff}, filter: 8});
        const sentinel = new RangeError('original setter');
        const app = {get editing(){return null;}, set editing(_){throw sentinel;}, filter: 0};
        assert.throws(() => apply(app, 7), error => error === sentinel);
        assert.equal(app.filter, 0);
    "#;
    let mut node = Command::new("node")
        .args(["--input-type=module", "--eval", script])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    node.stdin
        .take()
        .unwrap()
        .write_all(module.source().as_bytes())
        .unwrap();
    assert!(node.wait().unwrap().success());
}
