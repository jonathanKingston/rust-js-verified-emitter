use backend_js::{CheckedExternalTargets, lower_unit_with_external_targets};
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};

const ID: RecordId = RecordId(0);
const ROOT: FunctionId = FunctionId(0);
const WORD: Type = Type::UInt(UInt::U32);
const RW: RecordAccess = RecordAccess::ReadWrite;
const RECORD: Type = Type::External(ExternalType::Record {
    record: ID,
    access: RW,
});
const OPTION: Type = Type::External(ExternalType::OptionalU32Observation {
    record: ID,
    field: 0,
});
const PAYLOAD: Type = Type::External(ExternalType::U32Observation {
    record: ID,
    field: 0,
});
const EFFECTS: [HostCapabilityId; 5] = [
    HostCapabilityId(0),
    HostCapabilityId(1),
    HostCapabilityId(2),
    HostCapabilityId(3),
    HostCapabilityId(4),
];

fn observe(result: usize, effect: usize, operands: &[usize]) -> Instruction {
    Instruction {
        result: ValueId(result),
        operation: Operation::HostCall {
            capability: EFFECTS[effect],
            arguments: operands.iter().copied().map(ValueId).collect(),
        },
    }
}

fn edge(target: usize, arguments: &[usize]) -> Edge {
    Edge {
        target: BlockId(target),
        arguments: arguments.iter().copied().map(ValueId).collect(),
    }
}

fn storage(compare: ExternalEffect) -> CompilationUnit {
    let root = Function {
        parameters: vec![RECORD, WORD],
        result: Type::Unit,
        blocks: vec![
            Block {
                parameters: vec![(ValueId(0), RECORD), (ValueId(1), WORD)],
                instructions: vec![observe(2, 0, &[0]), observe(3, 1, &[2])],
                terminator: Terminator::Branch {
                    condition: ValueId(3),
                    yes: edge(1, &[]),
                    no: edge(2, &[0, 1, 2]),
                },
            },
            Block {
                parameters: vec![],
                instructions: vec![Instruction {
                    result: ValueId(4),
                    operation: Operation::Literal(Value::Unit),
                }],
                terminator: Terminator::Return(ValueId(4)),
            },
            Block {
                parameters: vec![
                    (ValueId(5), RECORD),
                    (ValueId(6), WORD),
                    (ValueId(7), OPTION),
                ],
                instructions: vec![observe(8, 2, &[7]), observe(9, 3, &[8, 6])],
                terminator: Terminator::Branch {
                    condition: ValueId(9),
                    yes: edge(3, &[5, 6]),
                    no: edge(1, &[]),
                },
            },
            Block {
                parameters: vec![(ValueId(10), RECORD), (ValueId(11), WORD)],
                instructions: vec![observe(12, 4, &[10, 11])],
                terminator: Terminator::Return(ValueId(12)),
            },
        ],
    };
    let contracts = [
        (
            "capture",
            vec![RECORD],
            OPTION,
            ExternalEffect::ReadOptionalU32Field {
                record: ID,
                field: 0,
                access: RW,
            },
        ),
        (
            "null",
            vec![OPTION],
            Type::Bool,
            ExternalEffect::IsNullOptionalU32 {
                record: ID,
                field: 0,
            },
        ),
        (
            "payload",
            vec![OPTION],
            PAYLOAD,
            ExternalEffect::ReadOptionalU32Payload {
                record: ID,
                field: 0,
            },
        ),
        ("compare", vec![PAYLOAD, WORD], Type::Bool, compare),
        (
            "set_mark",
            vec![RECORD, WORD],
            Type::Unit,
            ExternalEffect::WriteDataField {
                record: ID,
                field: 1,
            },
        ),
    ];
    let capabilities = contracts
        .iter()
        .map(|(name, parameters, result, _)| HostCapability {
            name: (*name).into(),
            parameters: parameters.clone(),
            result: *result,
        })
        .collect();
    CompilationUnit::validate_with_external_hosts(
        vec![root],
        vec![Export {
            name: "match_editing".into(),
            function: ROOT,
        }],
        PointerWidth::Bits64,
        vec![RecordLayout {
            fields: vec![
                RecordField {
                    name: "editing".into(),
                    ty: Type::Option(core_ir::OptionPayload::UInt(core_ir::UInt::U32)),
                },
                RecordField {
                    name: "mark".into(),
                    ty: WORD,
                },
            ],
        }],
        vec![],
        capabilities,
        ExternalAbi {
            roots: vec![ROOT],
            capabilities: EFFECTS
                .into_iter()
                .zip(contracts)
                .map(|(id, (_, _, _, effect))| ExternalCapability { id, effect })
                .collect(),
        },
    )
    .unwrap()
}

#[test]
fn late_optional_values_and_payloads_retain_native_shape_and_order() {
    let node = r#"
        import assert from 'node:assert/strict';
        let source = '';
        for await (const chunk of process.stdin) source += chunk;
        const {match_editing} = await import('data:text/javascript,' + encodeURIComponent(source));
        function capture(value, trace) {
            let reads = 0;
            return {
                get editing() {
                    ++reads;
                    trace.push('editing');
                    if (reads === 1) return null;
                    if (reads > 2) throw new Error('unexpected reread');
                    return value;
                },
                mark: 0,
            };
        }
        const trace = [];
        const matching = capture({get value() {trace.push('payload'); return 7;}}, trace);
        match_editing(matching, 7);
        assert.equal(matching.mark, 7);
        assert.deepEqual(trace.splice(0), ['editing', 'editing', 'payload']);

        for (const value of [null, 3, {value: '7'}]) {
            const app = capture(value, trace);
            match_editing(app, 7);
            assert.equal(app.mark, 0);
            assert.deepEqual(trace.splice(0), ['editing', 'editing']);
        }
        const undefinedLater = capture(undefined, trace);
        assert.throws(() => match_editing(undefinedLater, 7), TypeError);
        assert.equal(undefinedLater.mark, 0);

        const sentinel = new RangeError('payload error');
        const error = capture({get value() {throw sentinel;}}, []);
        assert.throws(() => match_editing(error, 7), caught => caught === sentinel);
        assert.equal(error.mark, 0);
    "#;
    for compare in [
        ExternalEffect::EqualsU32 {
            record: ID,
            field: 0,
        },
        ExternalEffect::CompareObservedU32 {
            op: Comparison::Equal,
        },
    ] {
        let generated = lower_unit_with_external_targets(
            &storage(compare),
            &[],
            &[],
            None,
            CheckedExternalTargets {
                roots: &[ROOT],
                effects: &EFFECTS,
            },
        )
        .unwrap();
        let mut child = Command::new("node")
            .args(["--input-type=module", "--eval", node])
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(generated.source().as_bytes())
            .unwrap();
        assert!(child.wait().unwrap().success());
    }
}
