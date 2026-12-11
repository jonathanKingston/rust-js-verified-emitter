use core_ir::*;

const ELEMENT: RecordId = RecordId(0);
const OPEN: HostCapabilityId = HostCapabilityId(0);
const FIELD: HostCapabilityId = HostCapabilityId(1);
const ARRAY_TOKEN: u64 = 18;
const ITEM_TOKEN: u64 = 55;

fn instruction(result: usize, operation: Operation) -> Instruction {
    Instruction {
        result: ValueId(result),
        operation,
    }
}

fn fixture() -> Function {
    let index_type = Type::UInt(UInt::Usize);
    Function {
        parameters: vec![index_type],
        result: Type::Bool,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), index_type)],
            instructions: vec![
                instruction(
                    1,
                    Operation::HostCall {
                        capability: OPEN,
                        arguments: vec![],
                    },
                ),
                instruction(2, Operation::WireVectorLength(ValueId(1))),
                instruction(
                    3,
                    Operation::WireVectorIndex {
                        vector: ValueId(1),
                        index: ValueId(0),
                    },
                ),
                instruction(
                    4,
                    Operation::HostCall {
                        capability: FIELD,
                        arguments: vec![ValueId(3)],
                    },
                ),
            ],
            terminator: Terminator::Return(ValueId(4)),
        }],
    }
}

fn unit(function: Function, profile: PointerWidth) -> Result<CompilationUnit, UnitError> {
    CompilationUnit::validate_with_hosts(
        vec![function],
        vec![Export {
            name: "read".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        profile,
        vec![RecordLayout {
            fields: vec![RecordField {
                name: "enabled".into(),
                ty: Type::Bool,
            }],
        }],
        vec![],
        vec![
            HostCapability {
                name: "array".into(),
                parameters: vec![],
                result: Type::WireVector(ELEMENT),
            },
            HostCapability {
                name: "enabled".into(),
                parameters: vec![Type::WireRecord(ELEMENT)],
                result: Type::Bool,
            },
        ],
    )
}

struct Observations {
    lengths: std::vec::IntoIter<Result<u64, HostFailure>>,
    fail_lookup: bool,
    events: Vec<(&'static str, u64)>,
}

impl Host for Observations {
    fn call(&mut self, capability: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
        match capability.name.as_str() {
            "array" => {
                assert!(args.is_empty());
                self.events.push(("array", ARRAY_TOKEN));
                Ok(Value::WireVector {
                    element: ELEMENT,
                    token: ARRAY_TOKEN,
                })
            }
            "enabled" => {
                assert_eq!(
                    args,
                    &[Value::WireRecord {
                        record: ELEMENT,
                        token: ITEM_TOKEN
                    }]
                );
                self.events.push(("enabled", ITEM_TOKEN));
                Ok(Value::Bool(true))
            }
            _ => panic!("unrecognized reference host capability"),
        }
    }

    fn wire_vector_length(&mut self, element: RecordId, token: u64) -> Result<u64, HostFailure> {
        assert_eq!((element, token), (ELEMENT, ARRAY_TOKEN));
        self.events.push(("length", token));
        self.lengths
            .next()
            .expect("reference host length observation")
    }

    fn wire_vector_element(
        &mut self,
        element: RecordId,
        token: u64,
        index: u64,
    ) -> Result<u64, HostFailure> {
        assert_eq!((element, token), (ELEMENT, ARRAY_TOKEN));
        self.events.push(("index", index));
        if self.fail_lookup {
            return Err(HostFailure {
                message: "element getter".into(),
            });
        }
        Ok(ITEM_TOKEN)
    }
}

fn run(
    profile: PointerWidth,
    index: u64,
    lengths: Vec<Result<u64, HostFailure>>,
    fail_lookup: bool,
) -> (Result<Value, ExecutionError>, Vec<(&'static str, u64)>) {
    let unit = unit(fixture(), profile).unwrap();
    let mut host = Observations {
        lengths: lengths.into_iter(),
        fail_lookup,
        events: vec![],
    };
    let result = unit.execute_with_host(
        FunctionId(0),
        &[Value::UInt {
            ty: UInt::Usize,
            value: index,
        }],
        30,
        &mut unit.record_storage(),
        &mut host,
    );
    (result, host.events)
}

#[test]
fn fresh_bounds_follow_prior_length_and_preserve_the_original_index() {
    let observed = vec![
        ("array", ARRAY_TOKEN),
        ("length", ARRAY_TOKEN),
        ("length", ARRAY_TOKEN),
    ];
    assert_eq!(
        run(PointerWidth::Bits64, 0, vec![Ok(1), Ok(0)], false),
        (
            Err(ExecutionError::Trap(Trap::IndexOutOfBounds)),
            observed.clone()
        ),
    );
    assert_eq!(
        run(PointerWidth::Bits64, u64::MAX, vec![Ok(2), Ok(2)], false),
        (
            Err(ExecutionError::Trap(Trap::IndexOutOfBounds)),
            observed.clone()
        ),
    );
    let mut read = observed;
    read.extend([("index", 9007199254740993), ("enabled", ITEM_TOKEN)]);
    assert_eq!(
        run(
            PointerWidth::Bits64,
            9007199254740993,
            vec![Ok(0), Ok(9007199254740994)],
            false
        ),
        (Ok(Value::Bool(true)), read),
    );
}

#[test]
fn length_and_element_failures_stop_later_observations() {
    let cause = HostFailure {
        message: "length getter".into(),
    };
    assert_eq!(
        run(
            PointerWidth::Bits64,
            0,
            vec![Ok(1), Err(cause.clone())],
            false
        ),
        (
            Err(ExecutionError::WireObservation(cause)),
            vec![
                ("array", ARRAY_TOKEN),
                ("length", ARRAY_TOKEN),
                ("length", ARRAY_TOKEN)
            ]
        ),
    );
    assert_eq!(
        run(PointerWidth::Bits64, 1, vec![Ok(2), Ok(2)], true),
        (
            Err(ExecutionError::WireObservation(HostFailure {
                message: "element getter".into()
            })),
            vec![
                ("array", ARRAY_TOKEN),
                ("length", ARRAY_TOKEN),
                ("length", ARRAY_TOKEN),
                ("index", 1)
            ]
        ),
    );
    assert_eq!(
        run(PointerWidth::Bits32, 0, vec![Ok(1u64 << 32)], false),
        (
            Err(ExecutionError::WireLengthOutOfRange),
            vec![("array", ARRAY_TOKEN), ("length", ARRAY_TOKEN)]
        ),
    );
}

#[test]
fn a_wire_array_cannot_use_pure_owned_vector_length() {
    let mut function = fixture();
    function.blocks[0].instructions[1].operation = Operation::VectorLength(ValueId(1));
    assert!(matches!(
        unit(function, PointerWidth::Bits64),
        Err(UnitError::Function {
            error: ValidationError::ExpectedVector(ValueId(1)),
            ..
        }),
    ));
    let mut function = fixture();
    function.result = Type::WireVector(ELEMENT);
    function.blocks[0].terminator = Terminator::Return(ValueId(1));
    assert!(matches!(
        unit(function, PointerWidth::Bits64),
        Err(UnitError::WireExport(FunctionId(0))),
    ));
}
