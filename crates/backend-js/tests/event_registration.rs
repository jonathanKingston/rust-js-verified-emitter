//! Closed Core fixture. No callback name or raw function value in the source IR.
use backend_js::{CheckedExternalTargets, HostImport, lower_unit_with_external_targets};
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};
const STATE: RecordId = RecordId(0);
const EVENT: RecordId = RecordId(1);
const HANDLE: RecordId = RecordId(2);
const CREATE: FunctionId = FunctionId(0);
const FIRST: FunctionId = FunctionId(1);
const SECOND: FunctionId = FunctionId(2);
const U32: Type = Type::UInt(UInt::U32);
const LIVE: ExternalType = ExternalType::Record {
    record: STATE,
    access: RecordAccess::ReadWrite,
};
const IDS: [HostCapabilityId; 4] = [
    HostCapabilityId(0),
    HostCapabilityId(1),
    HostCapabilityId(2),
    HostCapabilityId(3),
];
fn register(target: FunctionId) -> ExternalEffect {
    ExternalEffect::RegisterEvent {
        constructor: CREATE,
        target,
        state: STATE,
        event: EVENT,
        handle: HANDLE,
    }
}
fn inst(id: usize, operation: Operation) -> Instruction {
    Instruction {
        result: ValueId(id),
        operation,
    }
}
fn call(id: usize, capability: HostCapabilityId, args: Vec<ValueId>) -> Instruction {
    inst(
        id,
        Operation::HostCall {
            capability,
            arguments: args,
        },
    )
}
fn program(
    change: impl FnOnce(&mut Vec<Function>, &mut Vec<Export>, &mut ExternalAbi),
) -> Result<CompilationUnit, UnitError> {
    let row = |name: &str| RecordLayout {
        fields: vec![RecordField {
            name: name.into(),
            ty: U32,
        }],
    };
    let make = Function {
        parameters: vec![],
        result: Type::Record(STATE),
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![
                call(0, IDS[0], vec![]),
                call(1, IDS[1], vec![]),
                call(2, IDS[2], vec![]),
                inst(
                    3,
                    Operation::RecordField {
                        record: ValueId(2),
                        field: 0,
                    },
                ),
                inst(
                    4,
                    Operation::Record {
                        record: STATE,
                        fields: vec![ValueId(3)],
                    },
                ),
            ],
            terminator: Terminator::Return(ValueId(4)),
        }],
    };
    let handler = || Function {
        parameters: vec![Type::External(LIVE), Type::Record(EVENT)],
        result: Type::Unit,
        blocks: vec![Block {
            parameters: vec![
                (ValueId(0), Type::External(LIVE)),
                (ValueId(1), Type::Record(EVENT)),
            ],
            instructions: vec![
                inst(
                    2,
                    Operation::RecordField {
                        record: ValueId(1),
                        field: 0,
                    },
                ),
                call(3, IDS[3], vec![ValueId(0), ValueId(2)]),
            ],
            terminator: Terminator::Return(ValueId(3)),
        }],
    };
    let mut functions = vec![make, handler(), handler()];
    let mut exports = vec![Export {
        name: "create".into(),
        function: CREATE,
    }];
    let mut abi = ExternalAbi {
        roots: vec![],
        capabilities: [
            register(FIRST),
            register(FIRST),
            register(SECOND),
            ExternalEffect::WriteDataField {
                record: STATE,
                field: 0,
            },
        ]
        .into_iter()
        .zip(IDS)
        .map(|(effect, id)| ExternalCapability { id, effect })
        .collect(),
    };
    let mut caps: Vec<_> = (0..3)
        .map(|i| HostCapability {
            name: format!("bind{i}"),
            parameters: vec![],
            result: Type::Record(HANDLE),
        })
        .collect();
    caps.push(HostCapability {
        name: "set".into(),
        parameters: vec![Type::External(LIVE), U32],
        result: Type::Unit,
    });
    change(&mut functions, &mut exports, &mut abi);
    CompilationUnit::validate_with_external_hosts(
        functions,
        exports,
        PointerWidth::Bits64,
        vec![row("last"), row("raw"), row("raw")],
        vec![],
        caps,
        abi,
    )
}
fn raw(x: u64) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: x,
    }
}
#[derive(Default)]
struct Reference {
    targets: Vec<FunctionId>,
    writes: Vec<Vec<Value>>,
    bad: bool,
}
impl Host for Reference {
    fn register_event(&mut self, _: &HostCapability, id: FunctionId) -> Result<Value, HostFailure> {
        self.targets.push(id);
        Ok(Value::record(
            if self.bad { EVENT } else { HANDLE },
            vec![raw(id.0 as u64)],
        ))
    }
    fn call(&mut self, cap: &HostCapability, arguments: &[Value]) -> Result<Value, HostFailure> {
        assert_eq!(cap.name, "set");
        self.writes.push(arguments.to_vec());
        Ok(Value::Unit)
    }
}
#[test]
fn reference_splits_registration_from_later_writable_dispatch() {
    let unit = program(|_, _, _| {}).unwrap();
    let mut storage = unit.record_storage();
    let mut host = Reference::default();
    assert_eq!(
        unit.execute_with_host(CREATE, &[], 32, &mut storage, &mut host)
            .unwrap(),
        Value::record(STATE, vec![raw(2)])
    );
    assert_eq!(host.targets, [FIRST, FIRST, SECOND]);
    assert!(host.writes.is_empty());
    let live = Value::External(ExternalHandle::new(LIVE, 77));
    unit.execute_with_host(
        host.targets[0],
        &[live.clone(), Value::record(EVENT, vec![raw(42)])],
        32,
        &mut storage,
        &mut host,
    )
    .unwrap();
    assert_eq!(host.writes, vec![vec![live, raw(42)]]);
    let mut host = Reference {
        bad: true,
        ..Default::default()
    };
    assert!(matches!(
        unit.execute_with_host(CREATE, &[], 32, &mut storage, &mut host),
        Err(ExecutionError::HostResultShape(HostCapabilityId(0)))
    ));
    assert_eq!(host.targets, [FIRST]);
}
#[test]
fn refuses_forged_identity_and_routes() {
    for i in 0..8 {
        let result = program(|functions, exports, abi| match i {
            0 => abi.capabilities[0].effect = register(FunctionId(9)),
            1 => exports.push(Export {
                name: "leak".into(),
                function: FIRST,
            }),
            2 => functions[1].parameters[1] = Type::Record(HANDLE),
            3 => {
                functions[1].parameters[0] = Type::External(ExternalType::Record {
                    record: STATE,
                    access: RecordAccess::ReadOnly,
                })
            }
            4 => functions[1].blocks[0]
                .instructions
                .push(call(4, IDS[1], vec![])),
            5 => functions[0].blocks[0].instructions[0] = call(0, IDS[1], vec![]),
            6 => functions[1].blocks[0].instructions.push(inst(
                4,
                Operation::Call {
                    function: SECOND,
                    arguments: vec![ValueId(0), ValueId(1)],
                },
            )),
            _ => functions[0].result = Type::Record(HANDLE),
        });
        assert!(matches!(result, Err(UnitError::External(_))), "case {i}");
    }
}
#[test]
fn stable_private_identity_checked_handles_and_live_state() {
    let unit = program(|_, _, _| {}).unwrap();
    let imports = IDS[..3]
        .iter()
        .map(|&capability| HostImport {
            capability,
            specifier: "./events.mjs",
            exported_name: "register",
        })
        .collect::<Vec<_>>();
    let lower = |imports: &[HostImport<'_>], effects: &[HostCapabilityId]| {
        lower_unit_with_external_targets(
            &unit,
            imports,
            &[],
            None,
            CheckedExternalTargets {
                roots: &[],
                effects,
            },
        )
    };
    assert!(lower(&imports[..2], &IDS).is_err());
    assert!(lower(&imports, &IDS[..3]).is_err());
    assert!(backend_js::lower_unit_with_host_imports(&unit, &imports).is_err());
    let js = lower(&imports, &IDS).unwrap();
    assert_eq!(js.source(), lower(&imports, &IDS).unwrap().source());
    assert_eq!(
        js.scopes(),
        &js_tooling::analyse_module(js.source()).unwrap()
    );
    let mut child = Command::new("node")
        .args([
            "--input-type=module",
            "-e",
            include_str!("fixtures/event_registration.mjs"),
        ])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(js.source().as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
}

#[test]
#[ignore = "emits the Core fixture for the Chromium check with the generated browser host"]
fn chrome_event_module() {
    let unit = program(|_, _, _| {}).unwrap();
    let imports = IDS[..3]
        .iter()
        .map(|&capability| HostImport {
            capability,
            specifier: "../../dist/dom-checked.mjs",
            exported_name: "dom_event_function",
        })
        .collect::<Vec<_>>();
    let emit = || {
        lower_unit_with_external_targets(
            &unit,
            &imports,
            &[],
            None,
            CheckedExternalTargets {
                roots: &[],
                effects: &IDS,
            },
        )
        .unwrap()
    };
    let module = emit();
    assert_eq!(module.source(), emit().source());
    std::fs::write(
        std::env::var_os("CORE_EVENT_MODULE").unwrap(),
        module.source(),
    )
    .unwrap();
}
