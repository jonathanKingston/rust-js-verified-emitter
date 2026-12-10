use core_ir::*;
use std::sync::Arc;

const SCHEMA: RecordId = RecordId(0);
const TOKEN: u64 = 19;
const UINT: Type = Type::UInt(UInt::U32);
const OPEN: HostCapabilityId = HostCapabilityId(0);
const READ: HostCapabilityId = HostCapabilityId(1);

fn count(value: u64) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value,
    }
}

fn step(result: usize, operation: Operation) -> Instruction {
    Instruction {
        result: ValueId(result),
        operation,
    }
}

fn host_call(capability: HostCapabilityId, argument: usize) -> Operation {
    Operation::HostCall {
        capability,
        arguments: vec![ValueId(argument)],
    }
}

fn edge(target: usize) -> Edge {
    Edge {
        target: BlockId(target),
        arguments: vec![],
    }
}

fn reader() -> Function {
    Function {
        parameters: vec![],
        result: UINT,
        blocks: vec![
            Block {
                parameters: vec![],
                instructions: vec![
                    step(0, Operation::Literal(Value::Str(Arc::from("saved")))),
                    step(1, host_call(OPEN, 0)),
                ],
                terminator: Terminator::MatchOptionalRecord {
                    option: ValueId(1),
                    some: edge(1),
                    none: edge(2),
                },
            },
            Block {
                parameters: vec![(ValueId(2), Type::WireRecord(SCHEMA))],
                instructions: vec![step(3, host_call(READ, 2)), step(4, host_call(READ, 2))],
                terminator: Terminator::Return(ValueId(4)),
            },
            Block {
                parameters: vec![],
                instructions: vec![step(5, Operation::Literal(count(0)))],
                terminator: Terminator::Return(ValueId(5)),
            },
        ],
    }
}

fn build(function: Function) -> Result<CompilationUnit, UnitError> {
    CompilationUnit::validate_with_hosts(
        vec![function],
        vec![Export {
            name: "read".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        vec![RecordLayout {
            fields: vec![RecordField {
                name: "version".into(),
                ty: UINT,
            }],
        }],
        vec![],
        vec![
            HostCapability {
                name: "checked_open".into(),
                parameters: vec![Type::Str],
                result: Type::OptionalWireRecord(SCHEMA),
            },
            HostCapability {
                name: "observe_version".into(),
                parameters: vec![Type::WireRecord(SCHEMA)],
                result: UINT,
            },
        ],
    )
}

struct HostTrace {
    opened: Value,
    reads: std::vec::IntoIter<Result<Value, HostFailure>>,
    events: Vec<&'static str>,
}

impl Host for HostTrace {
    fn call(&mut self, capability: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
        match capability.name.as_str() {
            "checked_open" => {
                assert_eq!(args, &[Value::Str(Arc::from("saved"))]);
                self.events.push("open");
                Ok(self.opened.clone())
            }
            "observe_version" => {
                assert_eq!(
                    args,
                    &[Value::WireRecord {
                        record: SCHEMA,
                        token: TOKEN
                    }]
                );
                self.events.push("read");
                self.reads.next().expect("test host observation")
            }
            _ => panic!("unexpected {} in test host", capability.name),
        }
    }
}

fn execute(
    opened: Value,
    reads: Vec<Result<Value, HostFailure>>,
) -> (Result<Value, ExecutionError>, Vec<&'static str>) {
    let unit = build(reader()).unwrap();
    let mut host = HostTrace {
        opened,
        reads: reads.into_iter(),
        events: vec![],
    };
    let result = unit.execute_with_host(
        FunctionId(0),
        &[],
        40,
        &mut unit.record_storage(),
        &mut host,
    );
    (result, host.events)
}

#[test]
fn optional_wire_record_keeps_identity_and_repeats_observable_reads() {
    let some = Value::OptionalWireRecord {
        record: SCHEMA,
        token: Some(TOKEN),
    };
    assert_eq!(
        execute(some, vec![Ok(count(3)), Ok(count(7))]),
        (Ok(count(7)), vec!["open", "read", "read"]),
    );
    let none = Value::OptionalWireRecord {
        record: SCHEMA,
        token: None,
    };
    assert_eq!(execute(none, vec![]), (Ok(count(0)), vec!["open"]));
}

#[test]
fn wire_failures_stop_the_next_read_and_refuse_owned_or_wrong_nominal_results() {
    let some = Value::OptionalWireRecord {
        record: SCHEMA,
        token: Some(TOKEN),
    };
    let failure = HostFailure {
        message: "getter".into(),
    };
    assert_eq!(
        execute(some.clone(), vec![Err(failure.clone())]),
        (
            Err(ExecutionError::HostFailure {
                capability: READ,
                error: failure
            }),
            vec!["open", "read"]
        ),
    );
    assert_eq!(
        execute(some, vec![Ok(count(u64::from(u32::MAX) + 1))]),
        (
            Err(ExecutionError::HostResultOutOfRange(READ)),
            vec!["open", "read"]
        ),
    );
    assert_eq!(
        execute(
            Value::OptionalWireRecord {
                record: RecordId(1),
                token: Some(TOKEN)
            },
            vec![]
        ),
        (Err(ExecutionError::HostResultShape(OPEN)), vec!["open"]),
    );
    assert_eq!(
        execute(
            Value::OptionalRecord {
                record: SCHEMA,
                payload: None
            },
            vec![]
        ),
        (Err(ExecutionError::HostResultShape(OPEN)), vec!["open"]),
    );
}

#[test]
fn core_refuses_wire_literals_pure_projection_and_public_exports() {
    let mut projection = reader();
    projection.blocks[1].instructions[0].operation = Operation::RecordField {
        record: ValueId(2),
        field: 0,
    };
    assert!(matches!(
        build(projection),
        Err(UnitError::Function {
            error: ValidationError::ExpectedRecord(ValueId(2)),
            ..
        }),
    ));
    let mut literal = reader();
    literal.blocks[0].instructions[1].operation = Operation::Literal(Value::OptionalWireRecord {
        record: SCHEMA,
        token: None,
    });
    assert!(matches!(
        build(literal),
        Err(UnitError::Function {
            error: ValidationError::LiteralOutOfRange,
            ..
        }),
    ));
    let mut exported = reader();
    exported.result = Type::OptionalWireRecord(SCHEMA);
    exported.blocks.truncate(1);
    exported.blocks[0].terminator = Terminator::Return(ValueId(1));
    assert!(matches!(
        build(exported),
        Err(UnitError::WireExport(FunctionId(0)))
    ));
}
