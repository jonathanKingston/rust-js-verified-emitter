use super::*;
use backend_js::{CheckedExternalTargets, HostImport};
use std::{
    io::Write,
    process::{Command, Stdio},
};

const ROOT: c::FunctionId = c::FunctionId(0);
const ROWS: c::FunctionId = c::FunctionId(1);
const RECONCILE: c::FunctionId = c::FunctionId(2);
const FINISH: c::FunctionId = c::FunctionId(3);
const PARENT: c::RecordId = c::RecordId(0);
const ELEMENT: c::RecordId = c::RecordId(1);
const TASK: c::RecordId = c::RecordId(2);
const REPORT: c::HostCapabilityId = c::HostCapabilityId(0);
const COMPLETE: c::HostCapabilityId = c::HostCapabilityId(1);

fn emit(profile: c::PointerWidth) -> String {
    let mut capabilities = vec![
        c::HostCapability {
            name: "reconcile".into(),
            parameters: vec![c::Type::Bool],
            result: c::Type::Unit,
        },
        c::HostCapability {
            name: "finish".into(),
            parameters: vec![U32],
            result: c::Type::Unit,
        },
    ];
    let mut abi = c::ExternalAbi {
        roots: vec![ROOT],
        capabilities: vec![],
    };
    let rows = lower(
        Layout {
            element: ELEMENT,
            row: TASK,
            row_id: 0,
            parent: PARENT,
            editing: 0,
        },
        RECONCILE,
        FINISH,
        &mut Effects {
            function: ROWS,
            capabilities: &mut capabilities,
            abi: &mut abi,
        },
    );
    let [list, candidate, array, editing] = rows.parameters.as_slice() else {
        unreachable!()
    };
    let [list, candidate, array, editing] = [*list, *candidate, *array, *editing];
    let live = c::Type::External(c::ExternalType::Record {
        record: PARENT,
        access: super::super::RW,
    });
    let mut root = Effects {
        function: ROOT,
        capabilities: &mut capabilities,
        abi: &mut abi,
    };
    let capture = root.add(
        "editing",
        c::ExternalEffect::ReadOptionalU32Field {
            record: PARENT,
            field: 0,
            access: super::super::RW,
        },
        &[live],
        editing,
    );
    let empty = root.add(
        "allocate",
        c::ExternalEffect::EmptyDetachedVector { element: TASK },
        &[],
        array,
    );
    let append = root.add(
        "append",
        c::ExternalEffect::AppendRecord { element: TASK },
        &[array, U32],
        c::Type::Unit,
    );
    let driver = c::Function {
        parameters: vec![live],
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: vec![(c::ValueId(0), live)],
            instructions: vec![
                host(1, capture, &[0]),
                host(2, empty, &[]),
                word(3, 1),
                host(4, append, &[2, 3]),
                word(5, 2),
                host(6, append, &[2, 5]),
                word(7, 17),
                instruction(
                    8,
                    c::Operation::Record {
                        record: ELEMENT,
                        fields: vec![c::ValueId(7)],
                    },
                ),
                instruction(9, c::Operation::OptionalRecordNone(ELEMENT)),
                instruction(
                    10,
                    c::Operation::Call {
                        function: ROWS,
                        arguments: [8, 9, 2, 1].map(c::ValueId).into(),
                    },
                ),
            ],
            terminator: c::Terminator::Return(c::ValueId(10)),
        }],
    };
    // The two test callbacks observe the loop protocol without a DOM shim.
    let task = c::Type::External(c::ExternalType::Record {
        record: TASK,
        access: RO,
    });
    let reconcile = c::Function {
        parameters: vec![list, task, c::Type::Bool, candidate],
        result: candidate,
        blocks: vec![c::Block {
            parameters: vec![
                (c::ValueId(0), list),
                (c::ValueId(1), task),
                (c::ValueId(2), c::Type::Bool),
                (c::ValueId(3), candidate),
            ],
            instructions: vec![
                host(4, REPORT, &[2]),
                instruction(5, c::Operation::OptionalRecordSome(c::ValueId(0))),
            ],
            terminator: c::Terminator::Return(c::ValueId(5)),
        }],
    };
    let finish = c::Function {
        parameters: vec![candidate],
        result: c::Type::Unit,
        blocks: vec![
            c::Block {
                parameters: vec![(c::ValueId(0), candidate)],
                instructions: vec![],
                terminator: c::Terminator::MatchOptionalRecord {
                    option: c::ValueId(0),
                    some: edge(1, &[]),
                    none: edge(2, &[]),
                },
            },
            c::Block {
                parameters: vec![(c::ValueId(1), list)],
                instructions: vec![
                    instruction(
                        2,
                        c::Operation::RecordField {
                            record: c::ValueId(1),
                            field: 0,
                        },
                    ),
                    host(3, COMPLETE, &[2]),
                ],
                terminator: c::Terminator::Return(c::ValueId(3)),
            },
            c::Block {
                parameters: vec![],
                instructions: vec![],
                terminator: c::Terminator::Trap(c::Trap::Explicit),
            },
        ],
    };
    let field = |name: &str, ty| c::RecordLayout {
        fields: vec![c::RecordField {
            name: name.into(),
            ty,
        }],
    };
    let effects: Vec<_> = abi.capabilities.iter().map(|entry| entry.id).collect();
    let unit = c::CompilationUnit::validate_with_external_hosts(
        vec![driver, rows, reconcile, finish],
        vec![c::Export {
            name: "drive_rows".into(),
            function: ROOT,
        }],
        profile,
        vec![
            field(
                "editing",
                c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
            ),
            field("raw", U32),
            field("id", U32),
        ],
        vec![],
        capabilities,
        abi,
    )
    .unwrap();
    let specifier = "data:text/javascript,export function report(active){globalThis.report(active)};export function finish(cursor){globalThis.finish(cursor)}";
    let imports =
        [(REPORT, "report"), (COMPLETE, "finish")].map(|(capability, exported_name)| HostImport {
            capability,
            specifier,
            exported_name,
        });
    backend_js::lower_unit_with_external_targets(
        &unit,
        &imports,
        &[],
        None,
        CheckedExternalTargets {
            roots: &[ROOT],
            effects: &effects,
        },
    )
    .unwrap()
    .source()
    .to_owned()
}

#[test]
fn row_loop_observes_editing_for_each_row_and_threads_the_final_cursor() {
    let script = r#"
        import assert from 'node:assert/strict';
        let source = '';
        for await (const chunk of process.stdin) source += chunk;
        const {drive_rows: run} = await import('data:text/javascript,' + encodeURIComponent(source));
        const trace = [];
        const payloadError = new Error('payload');
        const reconcileError = new Error('reconcile');
        let abort = false;
        globalThis.report = active => {
            trace.push(active);
            if (abort) throw reconcileError;
        };
        globalThis.finish = cursor => {trace.push('finish:' + cursor);};
        function app(values) {
            let guard = true;
            let row = 0;
            return {
                get editing() {
                    if (guard) {guard = false; return null;}
                    if (values === null) return null;
                    return { get value() {
                        trace.push('payload:' + row);
                        const current = values[row++];
                        if (current instanceof Error) throw current;
                        return current;
                    }};
                },
            };
        }
        run(app([1, 2]));
        assert.deepEqual(trace.splice(0), ['payload:0', true, 'payload:1', true, 'finish:17']);
        run(app(['1', 2]));
        assert.deepEqual(trace.splice(0), ['payload:0', false, 'payload:1', true, 'finish:17']);
        run(app(null));
        assert.deepEqual(trace.splice(0), [false, false, 'finish:17']);
        assert.throws(() => run(app([1, payloadError])), error => error === payloadError);
        assert.deepEqual(trace.splice(0), ['payload:0', true, 'payload:1']);
        abort = true;
        assert.throws(() => run(app([1, 2])), error => error === reconcileError);
        assert.deepEqual(trace, ['payload:0', true]);
    "#;
    for profile in [c::PointerWidth::Bits32, c::PointerWidth::Bits64] {
        let mut child = Command::new("node")
            .args(["--input-type=module", "--eval", script])
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(emit(profile).as_bytes())
            .unwrap();
        assert!(child.wait().unwrap().success());
    }
}
