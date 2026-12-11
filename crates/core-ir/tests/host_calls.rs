use core_ir::*;
use std::sync::Arc;

const CAPABILITY: HostCapabilityId = HostCapabilityId(0);
const SNAPSHOT: RecordId = RecordId(0);
const COUNTER: RecordId = RecordId(1);
const COUNT: Type = Type::UInt(UInt::U32);
const STATE: Type = Type::RecordRef {
    record: COUNTER,
    access: RecordAccess::ReadWrite,
};

fn count(value: u64) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value,
    }
}
fn ins(result: usize, operation: Operation) -> Instruction {
    Instruction {
        result: ValueId(result),
        operation,
    }
}
fn edge(target: usize, arguments: &[usize]) -> Edge {
    Edge {
        target: BlockId(target),
        arguments: arguments.iter().copied().map(ValueId).collect(),
    }
}
fn layout(field: &str) -> RecordLayout {
    RecordLayout {
        fields: vec![RecordField {
            name: field.into(),
            ty: COUNT,
        }],
    }
}
fn capability() -> HostCapability {
    HostCapability {
        name: "read_snapshot".into(),
        parameters: vec![Type::Str],
        result: Type::OptionalRecord(SNAPSHOT),
    }
}

fn program() -> Function {
    Function {
        parameters: vec![STATE],
        result: COUNT,
        blocks: vec![
            Block {
                parameters: vec![(ValueId(0), STATE)],
                instructions: vec![
                    ins(1, Operation::Literal(count(1))),
                    ins(
                        2,
                        Operation::RecordWrite {
                            record: ValueId(0),
                            field: 0,
                            value: ValueId(1),
                        },
                    ),
                    ins(3, Operation::Literal(Value::Str(Arc::from("cart-list")))),
                    ins(
                        4,
                        Operation::HostCall {
                            capability: CAPABILITY,
                            arguments: vec![ValueId(3)],
                        },
                    ),
                    ins(5, Operation::Literal(count(2))),
                    ins(
                        6,
                        Operation::RecordWrite {
                            record: ValueId(0),
                            field: 0,
                            value: ValueId(5),
                        },
                    ),
                ],
                terminator: Terminator::MatchOptionalRecord {
                    option: ValueId(4),
                    some: edge(1, &[]),
                    none: edge(2, &[]),
                },
            },
            Block {
                parameters: vec![(ValueId(7), Type::Record(SNAPSHOT))],
                instructions: vec![ins(
                    8,
                    Operation::RecordField {
                        record: ValueId(7),
                        field: 0,
                    },
                )],
                terminator: Terminator::Return(ValueId(8)),
            },
            Block {
                parameters: vec![],
                instructions: vec![ins(9, Operation::Literal(count(23)))],
                terminator: Terminator::Return(ValueId(9)),
            },
        ],
    }
}

fn build(
    function: Function,
    capabilities: Vec<HostCapability>,
) -> Result<CompilationUnit, UnitError> {
    CompilationUnit::validate_with_hosts(
        vec![function],
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        vec![layout("value"), layout("state")],
        vec![],
        capabilities,
    )
}

struct ReferenceHost {
    result: Result<Value, HostFailure>,
    calls: usize,
}

impl Host for ReferenceHost {
    fn call(
        &mut self,
        selected: &HostCapability,
        arguments: &[Value],
    ) -> Result<Value, HostFailure> {
        assert_eq!(selected, &capability());
        assert_eq!(arguments, &[Value::Str(Arc::from("cart-list"))]);
        self.calls += 1;
        self.result.clone()
    }
}

fn optional(record: RecordId, value: Value) -> Value {
    let Value::Record(payload) = Value::record(record, vec![value]) else {
        unreachable!("constructs a record")
    };
    Value::OptionalRecord {
        record: SNAPSHOT,
        payload: Some(payload),
    }
}

#[test]
fn host_outcomes_resume_once_or_preserve_only_prior_writes() {
    let unit = build(program(), vec![capability()]).unwrap();
    let none = Value::OptionalRecord {
        record: SNAPSHOT,
        payload: None,
    };
    let host_failure = HostFailure {
        message: "could not read".into(),
    };
    let cases = [
        (Ok(none), Ok(count(23)), 2),
        (Ok(optional(SNAPSHOT, count(41))), Ok(count(41)), 2),
        (
            Err(host_failure.clone()),
            Err(ExecutionError::HostFailure {
                capability: CAPABILITY,
                error: host_failure,
            }),
            1,
        ),
        (
            Ok(optional(COUNTER, count(9))),
            Err(ExecutionError::HostResultShape(CAPABILITY)),
            1,
        ),
        (
            Ok(optional(SNAPSHOT, count(u64::from(u32::MAX) + 1))),
            Err(ExecutionError::HostResultOutOfRange(CAPABILITY)),
            1,
        ),
    ];
    for (result, expected, state) in cases {
        let mut host = ReferenceHost { result, calls: 0 };
        let mut storage = unit.record_storage();
        let handle = storage
            .allocate(COUNTER, vec![count(0)], RecordAccess::ReadWrite)
            .unwrap();
        assert_eq!(
            unit.execute_with_host_and_storage(
                FunctionId(0),
                &[Value::RecordRef(handle.clone())],
                20,
                &mut storage,
                &mut host
            ),
            expected,
        );
        assert_eq!(host.calls, 1);
        assert_eq!(storage.read_scalar(&handle, 0), Ok(count(state)));
    }
}

#[test]
fn missing_host_and_fuel_cannot_invoke_or_erase_prior_writes() {
    let unit = build(program(), vec![capability()]).unwrap();
    let mut storage = unit.record_storage();
    let handle = storage
        .allocate(COUNTER, vec![count(0)], RecordAccess::ReadWrite)
        .unwrap();
    let input = [Value::RecordRef(handle.clone())];
    assert_eq!(
        unit.execute_in_storage(FunctionId(0), &input, 20, &mut storage),
        Err(ExecutionError::HostContextRequired(CAPABILITY)),
    );
    assert_eq!(storage.read_scalar(&handle, 0), Ok(count(1)));
    let none = Value::OptionalRecord {
        record: SNAPSHOT,
        payload: None,
    };
    let mut host = ReferenceHost {
        result: Ok(none),
        calls: 0,
    };
    assert_eq!(
        unit.execute_with_host_and_storage(FunctionId(0), &input, 3, &mut storage, &mut host),
        Err(ExecutionError::StepLimit),
    );
    assert_eq!(host.calls, 0);
}

fn function_error(error: ValidationError) -> UnitError {
    UnitError::Function {
        function: FunctionId(0),
        error,
    }
}

#[test]
fn only_declared_unique_typed_capabilities_can_be_called() {
    assert_eq!(
        build(program(), vec![]).unwrap_err(),
        function_error(ValidationError::UnknownHostCapability(CAPABILITY)),
    );
    assert_eq!(
        build(program(), vec![capability(), capability()]).unwrap_err(),
        UnitError::Host(HostCapabilityError::DuplicateName("read_snapshot".into())),
    );
    let mut wrong = capability();
    wrong.parameters.clear();
    assert_eq!(
        build(program(), vec![wrong]).unwrap_err(),
        function_error(ValidationError::HostArity {
            capability: CAPABILITY,
            expected: 0,
            actual: 1
        }),
    );
    let mut wrong = capability();
    wrong.parameters[0] = Type::Bool;
    assert_eq!(
        build(program(), vec![wrong]).unwrap_err(),
        function_error(ValidationError::TypeMismatch {
            value: ValueId(3),
            expected: Type::Bool,
            actual: Type::Str
        }),
    );
    let mut wrong = capability();
    wrong.parameters[0] = STATE;
    assert_eq!(
        build(program(), vec![wrong]).unwrap_err(),
        UnitError::Host(HostCapabilityError::BorrowedStorage {
            capability: CAPABILITY,
            ty: STATE
        }),
    );
}
