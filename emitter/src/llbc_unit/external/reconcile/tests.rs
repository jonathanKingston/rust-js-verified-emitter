use super::*;
use crate::llbc_unit::external::{RW, word};
use backend_js::{CheckedExternalTargets, HostImport};
use std::{
    io::Write,
    process::{Command, Stdio},
};

const ROOT: c::FunctionId = c::FunctionId(0);
const RECONCILE: c::FunctionId = c::FunctionId(1);
const REPORT: c::FunctionId = c::FunctionId(9);
const OUTPUT: c::HostCapabilityId = c::HostCapabilityId(0);
const APP: c::RecordId = c::RecordId(0);
const TASK: c::RecordId = c::RecordId(1);
const ELEMENT: c::RecordId = c::RecordId(2);

fn stub(parameters: Vec<c::Type>, result: c::Type, tail: c::Operation) -> c::Function {
    c::Function {
        blocks: vec![c::Block {
            parameters: params(0, &parameters),
            instructions: vec![instruction(10, tail)],
            terminator: c::Terminator::Return(c::ValueId(10)),
        }],
        parameters,
        result,
    }
}

fn emitted() -> String {
    let mut capabilities = vec![c::HostCapability {
        name: "test_report".into(),
        parameters: vec![U32],
        result: c::Type::Unit,
    }];
    let mut abi = c::ExternalAbi {
        roots: vec![ROOT],
        capabilities: vec![],
    };
    let layout = Layout {
        element: ELEMENT,
        row: TASK,
        id: 0,
    };
    let calls = Calls {
        new_row: c::FunctionId(2),
        update: c::FunctionId(3),
        item_id: c::FunctionId(4),
        append: c::FunctionId(5),
        insert_before: c::FunctionId(6),
        next: c::FunctionId(7),
        remove: c::FunctionId(8),
    };
    let reconcile = lower(
        layout,
        calls,
        &mut Effects {
            function: RECONCILE,
            capabilities: &mut capabilities,
            abi: &mut abi,
        },
    );
    let item = c::Type::Record(ELEMENT);
    let [_, task, _, candidate] = reconcile.parameters.as_slice() else {
        unreachable!()
    };
    let (task, candidate) = (*task, *candidate);
    let observed = c::Type::External(c::ExternalType::U32Observation {
        record: TASK,
        field: 0,
    });
    let root = c::Type::External(c::ExternalType::Record {
        record: APP,
        access: RW,
    });
    let capture = Effects {
        function: ROOT,
        capabilities: &mut capabilities,
        abi: &mut abi,
    }
    .add(
        "capture",
        c::ExternalEffect::CaptureRecord {
            record: APP,
            field: 0,
            parent_access: RW,
            access: RO,
        },
        &[root],
        task,
    );
    let driver = c::Function {
        parameters: vec![root, U32],
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: params(0, &[root, U32]),
            instructions: vec![
                host(2, capture, &[0]),
                instruction(
                    3,
                    c::Operation::Record {
                        record: ELEMENT,
                        fields: vec![c::ValueId(1)],
                    },
                ),
                instruction(4, c::Operation::OptionalRecordSome(c::ValueId(3))),
                instruction(5, c::Operation::Literal(c::Value::Bool(false))),
                call(6, RECONCILE, &[3, 2, 5, 4]),
                call(7, REPORT, &[6]),
            ],
            terminator: c::Terminator::Return(c::ValueId(7)),
        }],
    };
    let new_row = c::Function {
        parameters: vec![observed],
        result: item,
        blocks: vec![c::Block {
            parameters: params(0, &[observed]),
            instructions: vec![
                word(1, 10),
                instruction(
                    2,
                    c::Operation::Record {
                        record: ELEMENT,
                        fields: vec![c::ValueId(1)],
                    },
                ),
            ],
            terminator: c::Terminator::Return(c::ValueId(2)),
        }],
    };
    let report = c::Function {
        parameters: vec![candidate],
        result: c::Type::Unit,
        blocks: vec![
            c::Block {
                parameters: params(0, &[candidate]),
                instructions: vec![],
                terminator: c::Terminator::MatchOptionalRecord {
                    option: c::ValueId(0),
                    some: edge(1, &[]),
                    none: edge(2, &[]),
                },
            },
            c::Block {
                parameters: params(1, &[item]),
                instructions: vec![
                    instruction(
                        2,
                        c::Operation::RecordField {
                            record: c::ValueId(1),
                            field: 0,
                        },
                    ),
                    host(3, OUTPUT, &[2]),
                ],
                terminator: c::Terminator::Return(c::ValueId(3)),
            },
            c::Block {
                parameters: vec![],
                instructions: vec![word(4, 0), host(5, OUTPUT, &[4])],
                terminator: c::Terminator::Return(c::ValueId(5)),
            },
        ],
    };
    let unit_literal = || c::Operation::Literal(c::Value::Unit);
    let unit_ty = c::Type::Unit;
    let functions = vec![
        driver,
        reconcile,
        new_row,
        stub(vec![item, task, c::Type::Bool], unit_ty, unit_literal()),
        stub(
            vec![item],
            U32,
            c::Operation::RecordField {
                record: c::ValueId(0),
                field: 0,
            },
        ),
        stub(vec![item; 2], unit_ty, unit_literal()),
        stub(vec![item; 3], unit_ty, unit_literal()),
        stub(
            vec![item],
            candidate,
            c::Operation::OptionalRecordNone(ELEMENT),
        ),
        stub(vec![item], unit_ty, unit_literal()),
        report,
    ];
    let field = |name: &str, ty| c::RecordLayout {
        fields: vec![c::RecordField {
            name: name.into(),
            ty,
        }],
    };
    let effects: Vec<_> = abi.capabilities.iter().map(|entry| entry.id).collect();
    let unit = c::CompilationUnit::validate_with_external_hosts(
        functions,
        vec![c::Export {
            name: "drive".into(),
            function: ROOT,
        }],
        c::PointerWidth::Bits64,
        vec![
            field("task", c::Type::Record(TASK)),
            field("id", U32),
            field("raw", U32),
        ],
        vec![],
        capabilities,
        abi,
    )
    .unwrap();
    backend_js::lower_unit_with_external_targets(
        &unit, &[HostImport {
            capability: OUTPUT,
            specifier: "data:text/javascript,export function report(value){globalThis.report(value)}",
            exported_name: "report",
        }], &[], None, CheckedExternalTargets { roots: &[ROOT], effects: &effects },
    ).unwrap().source().to_owned()
}

#[test]
fn cursor_reconciliation_preserves_raw_comparisons_and_repeated_getters() {
    let script = r#"
        import assert from 'node:assert/strict';
        let source = '';
        for await (const chunk of process.stdin) source += chunk;
        const {drive} = await import('data:text/javascript,' + encodeURIComponent(source));
        const trace = [];
        globalThis.report = n => trace.push(n);
        function app(values) {
            let reads = 0;
            return {task: {get id() {
                if (reads++ < 3) return 0;
                trace.push('read:' + (reads - 4));
                const value = values[reads - 4];
                if (value instanceof Error) throw value;
                return value;
            }}};
        }
        drive(app([2, 2]), 1);
        assert.deepEqual(trace.splice(0), ['read:0', 'read:1', 0]);
        drive(app(['1', '1', '1']), 2);
        assert.deepEqual(trace.splice(0), ['read:0', 'read:1', 'read:2', 2]);
        drive(app([2, 2]), 2);
        assert.deepEqual(trace.splice(0), ['read:0', 'read:1', 0]);
        const sentinel = new Error('late ID access');
        assert.throws(() => drive(app([2, 1, sentinel]), 2), error => error === sentinel);
        assert.deepEqual(trace, ['read:0', 'read:1', 'read:2']);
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
        .write_all(emitted().as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
}
