use core_ir::{
    Block, BlockId, Boundary, CompilationUnit, Edge, ExecutionError, Export, ExternalAbi,
    ExternalAbiError, ExternalCapability, ExternalEffect, ExternalHandle, ExternalType, Function,
    FunctionId, Host, HostCapability, HostCapabilityError, HostCapabilityId, HostFailure,
    Instruction, Operation, PointerWidth, RecordAccess, RecordError, RecordField, RecordId,
    RecordLayout, Terminator, Type, UInt, UnitError, ValidationError, Value, ValueId,
    VectorElement,
};

const ROOT: RecordId = RecordId(0);
const ROW: RecordId = RecordId(1);
const RW: RecordAccess = RecordAccess::ReadWrite;
const RO: RecordAccess = RecordAccess::ReadOnly;
const ROOT_TYPE: Type = Type::External(ExternalType::Record {
    record: ROOT,
    access: RW,
});
const ROW_TYPE: Type = Type::External(ExternalType::Record {
    record: ROW,
    access: RO,
});
const READ_VECTOR: Type = Type::External(ExternalType::Vector {
    element: ROW,
    access: RO,
});
const WRITE_VECTOR: Type = Type::External(ExternalType::Vector {
    element: ROW,
    access: RW,
});
const READ: HostCapabilityId = HostCapabilityId(0);
const POSITIVE: HostCapabilityId = HostCapabilityId(1);
const WRITE: HostCapabilityId = HostCapabilityId(2);
const REMOVE: HostCapabilityId = HostCapabilityId(3);
const FORWARD: HostCapabilityId = HostCapabilityId(4);
const SINK: HostCapabilityId = HostCapabilityId(5);

fn host(result: usize, capability: HostCapabilityId, arg: usize) -> Instruction {
    Instruction {
        result: ValueId(result),
        operation: Operation::HostCall {
            capability,
            arguments: vec![ValueId(arg)],
        },
    }
}

fn edge(target: usize, arguments: &[usize]) -> Edge {
    Edge {
        target: BlockId(target),
        arguments: arguments.iter().copied().map(ValueId).collect(),
    }
}

struct Fixture {
    functions: Vec<Function>,
    records: Vec<RecordLayout>,
    exports: Vec<Export>,
    hosts: Vec<HostCapability>,
    abi: ExternalAbi,
}

impl Fixture {
    fn validate(self) -> Result<CompilationUnit, UnitError> {
        CompilationUnit::validate_with_external_hosts(
            self.functions,
            self.exports,
            PointerWidth::Bits64,
            self.records,
            vec![],
            self.hosts,
            self.abi,
        )
    }
}

fn fixture() -> Fixture {
    Fixture {
        functions: vec![Function {
            parameters: vec![ROOT_TYPE],
            result: Type::Unit,
            blocks: vec![
                Block {
                    parameters: vec![(ValueId(0), ROOT_TYPE)],
                    instructions: vec![host(1, READ, 0), host(2, POSITIVE, 1)],
                    terminator: Terminator::Branch {
                        condition: ValueId(2),
                        yes: edge(1, &[0]),
                        no: edge(2, &[]),
                    },
                },
                Block {
                    parameters: vec![(ValueId(3), ROOT_TYPE)],
                    instructions: vec![host(4, WRITE, 3), host(5, REMOVE, 4), host(6, FORWARD, 5)],
                    terminator: Terminator::Jump(edge(0, &[3])),
                },
                Block {
                    parameters: vec![],
                    instructions: vec![Instruction {
                        result: ValueId(7),
                        operation: Operation::Literal(Value::Unit),
                    }],
                    terminator: Terminator::Return(ValueId(7)),
                },
            ],
        }],
        records: vec![
            RecordLayout {
                fields: vec![RecordField {
                    name: "rows".into(),
                    ty: Type::Vector(VectorElement::Record(ROW)),
                }],
            },
            RecordLayout {
                fields: vec![RecordField {
                    name: "raw".into(),
                    ty: Type::UInt(UInt::U32),
                }],
            },
        ],
        exports: vec![Export {
            name: "drain".into(),
            function: FunctionId(0),
        }],
        hosts: [
            ("capture_read", ROOT_TYPE, READ_VECTOR),
            ("length_positive", READ_VECTOR, Type::Bool),
            ("capture_write", ROOT_TYPE, WRITE_VECTOR),
            ("remove_first", WRITE_VECTOR, ROW_TYPE),
            ("read_then_checked_sink", ROW_TYPE, Type::Unit),
            ("checked_sink", Type::UInt(UInt::U32), Type::Unit),
        ]
        .into_iter()
        .map(|(name, arg, result)| HostCapability {
            name: name.into(),
            parameters: vec![arg],
            result,
        })
        .collect(),
        abi: ExternalAbi {
            roots: vec![FunctionId(0)],
            capabilities: [
                (
                    READ,
                    ExternalEffect::CaptureVector {
                        record: ROOT,
                        field: 0,
                        access: RO,
                    },
                ),
                (POSITIVE, ExternalEffect::LengthPositive { element: ROW }),
                (
                    WRITE,
                    ExternalEffect::CaptureVector {
                        record: ROOT,
                        field: 0,
                        access: RW,
                    },
                ),
                (REMOVE, ExternalEffect::RemoveFirst { element: ROW }),
                (
                    FORWARD,
                    ExternalEffect::CallU32Field {
                        record: ROW,
                        field: 0,
                        checked_host: SINK,
                    },
                ),
            ]
            .into_iter()
            .map(|(id, effect)| ExternalCapability { id, effect })
            .collect(),
        },
    }
}

fn handle(ty: Type, id: u64) -> Value {
    let Type::External(kind) = ty else {
        panic!("external type");
    };
    Value::External(ExternalHandle::new(kind, id))
}

#[derive(Default)]
struct Script {
    events: Vec<(String, u64)>,
    committed: bool,
    failure: bool,
    bad_identity: bool,
}

impl Host for Script {
    fn call(
        &mut self,
        capability: &HostCapability,
        arguments: &[Value],
    ) -> Result<Value, HostFailure> {
        let [Value::External(handle)] = arguments else {
            panic!("late scalar materialization or unchecked host call");
        };
        assert_eq!(arguments[0].ty(), capability.parameters[0]);
        self.events.push((capability.name.clone(), handle.token()));
        Ok(match capability.name.as_str() {
            "capture_read" => self::handle(READ_VECTOR, if self.committed { 703 } else { 701 }),
            "length_positive" => Value::Bool(handle.token() == 701),
            "capture_write" => self::handle(WRITE_VECTOR, 702),
            "remove_first" => {
                assert_eq!(handle.token(), 702);
                self.committed = true;
                self::handle(
                    if self.bad_identity {
                        ROOT_TYPE
                    } else {
                        ROW_TYPE
                    },
                    704,
                )
            }
            "read_then_checked_sink" => {
                assert!(self.committed);
                if self.failure {
                    return Err(HostFailure {
                        message: "original late host failure".into(),
                    });
                }
                Value::Unit
            }
            _ => panic!("unexpected host effect"),
        })
    }
}

fn run(unit: &CompilationUnit, host: &mut dyn Host) -> Result<Value, ExecutionError> {
    unit.execute_with_host(
        FunctionId(0),
        &[handle(ROOT_TYPE, 81)],
        100,
        &mut unit.record_storage(),
        host,
    )
}

#[test]
fn ordered_existing_host_calls_keep_distinct_captures_and_preserve_failure() {
    let unit = fixture().validate().unwrap();
    let ordered = [
        ("capture_read", 81),
        ("length_positive", 701),
        ("capture_write", 81),
        ("remove_first", 702),
        ("read_then_checked_sink", 704),
        ("capture_read", 81),
        ("length_positive", 703),
    ];
    let mut success = Script::default();
    assert_eq!(run(&unit, &mut success), Ok(Value::Unit));
    assert_eq!(
        success.events,
        ordered.map(|(name, token)| (name.into(), token))
    );

    let mut failure = Script {
        failure: true,
        ..Script::default()
    };
    assert_eq!(
        run(&unit, &mut failure),
        Err(ExecutionError::HostFailure {
            capability: FORWARD,
            error: HostFailure {
                message: "original late host failure".into()
            },
        })
    );
    assert!(failure.committed);
    assert_eq!(
        failure.events,
        ordered[..5]
            .iter()
            .map(|&(name, token)| (name.into(), token))
            .collect::<Vec<_>>()
    );

    let mut invalid = Script {
        bad_identity: true,
        ..Script::default()
    };
    assert_eq!(
        run(&unit, &mut invalid),
        Err(ExecutionError::HostResultShape(REMOVE))
    );
    assert!(invalid.committed);
    assert_eq!(invalid.events.len(), 4);
    assert!(
        unit.execute(FunctionId(0), &[handle(ROOT_TYPE, 81)], 100)
            .is_err()
    );
    assert!(
        unit.execute(FunctionId(0), &[handle(ROW_TYPE, 81)], 100)
            .is_err()
    );
}

#[test]
fn ordinary_units_and_unregistered_capabilities_refuse_external_handles() {
    let Fixture {
        functions,
        records,
        exports,
        hosts,
        ..
    } = fixture();
    assert!(matches!(
        CompilationUnit::validate_with_hosts(
            functions,
            exports,
            Boundary::CheckedRustScalars,
            PointerWidth::Bits64,
            records,
            vec![],
            hosts
        ),
        Err(UnitError::Host(HostCapabilityError::BorrowedStorage {
            capability: READ,
            ..
        }))
    ));

    let mut fixture = fixture();
    fixture.abi.capabilities.remove(1);
    assert!(matches!(
        fixture.validate(),
        Err(UnitError::Host(HostCapabilityError::BorrowedStorage {
            capability: POSITIVE,
            ..
        }))
    ));
}

#[test]
fn nominal_access_and_mapped_sink_must_match_the_validated_layout() {
    let mut wrong = fixture();
    wrong.abi.capabilities[0].effect = ExternalEffect::CaptureVector {
        record: ROOT,
        field: 1,
        access: RO,
    };
    assert_eq!(
        wrong.validate().unwrap_err(),
        UnitError::External(ExternalAbiError::InvalidCapability(READ))
    );

    let mut wrong = fixture();
    wrong.hosts[REMOVE.0].parameters = vec![READ_VECTOR];
    assert_eq!(
        wrong.validate().unwrap_err(),
        UnitError::External(ExternalAbiError::InvalidCapability(REMOVE))
    );

    let mut wrong = fixture();
    wrong.hosts[SINK.0].parameters = vec![Type::Bool];
    assert_eq!(
        wrong.validate().unwrap_err(),
        UnitError::External(ExternalAbiError::InvalidCapability(FORWARD))
    );

    let mut wrong = fixture();
    wrong.abi.capabilities[3].effect = ExternalEffect::RemoveFirst { element: ROOT };
    assert_eq!(
        wrong.validate().unwrap_err(),
        UnitError::External(ExternalAbiError::InvalidCapability(REMOVE))
    );

    let mut wrong = fixture();
    wrong.abi.capabilities.push(wrong.abi.capabilities[0]);
    assert_eq!(
        wrong.validate().unwrap_err(),
        UnitError::External(ExternalAbiError::InvalidCapability(READ))
    );
}

#[test]
fn conditional_roots_require_one_writable_receiver_and_exact_scalar_arguments() {
    let invalid = UnitError::External(ExternalAbiError::InvalidRoot(FunctionId(0)));
    for (parameters, result) in [
        (vec![ROW_TYPE], Type::Bool),
        (vec![ROW_TYPE, Type::Bool], Type::Record(ROOT)),
        (vec![ROOT_TYPE], Type::Record(ROW)),
        (vec![ROW_TYPE], Type::Str),
        (vec![ROOT_TYPE], Type::String),
        (vec![Type::Str], Type::OptionalRecord(ROOT)),
        (
            vec![Type::Str],
            Type::Option(core_ir::OptionPayload::Record(RecordId(80))),
        ),
        (
            vec![Type::String],
            Type::Option(core_ir::OptionPayload::Record(ROOT)),
        ),
        (vec![ROOT_TYPE, ROOT_TYPE], Type::Bool),
        (vec![ROOT_TYPE, Type::UInt(UInt::U32)], Type::Bool),
        (vec![ROOT_TYPE, Type::Str], Type::Bool),
        (
            vec![ROOT_TYPE, Type::Str, Type::UInt(UInt::U32)],
            Type::Bool,
        ),
        (
            vec![ROOT_TYPE, Type::UInt(UInt::U32), Type::String],
            Type::Bool,
        ),
        (vec![ROOT_TYPE, Type::Bool, Type::Bool], Type::Bool),
        (vec![ROOT_TYPE, Type::Bool], Type::Unit),
        (vec![ROOT_TYPE, Type::Bool], ROOT_TYPE),
    ] {
        let mut wrong = fixture();
        wrong.functions[0].parameters = parameters;
        wrong.functions[0].result = result;
        assert_eq!(wrong.validate().unwrap_err(), invalid);
    }
}

#[test]
fn wire_borrow_requires_the_guarded_readonly_parameter_and_original_nominal() {
    let source = || {
        let mut f = fixture();
        f.hosts = vec![HostCapability {
            name: "borrow".into(),
            parameters: vec![ROW_TYPE],
            result: Type::WireRecord(ROW),
        }];
        f.abi.capabilities = vec![ExternalCapability {
            id: READ,
            effect: ExternalEffect::BorrowWireRecord { record: ROW },
        }];
        f.functions[0] = Function {
            parameters: vec![ROW_TYPE],
            result: Type::String,
            blocks: vec![Block {
                parameters: vec![(ValueId(0), ROW_TYPE)],
                instructions: vec![
                    host(1, READ, 0),
                    Instruction {
                        result: ValueId(2),
                        operation: Operation::Literal(Value::Str("".into())),
                    },
                    Instruction {
                        result: ValueId(3),
                        operation: Operation::StringFromStr(ValueId(2)),
                    },
                ],
                terminator: Terminator::Return(ValueId(3)),
            }],
        };
        f
    };
    source().validate().unwrap();
    let invalid = UnitError::External(ExternalAbiError::InvalidCapability(READ));
    let mut wrong = source();
    wrong.hosts[0].result = Type::WireRecord(ROOT);
    assert_eq!(wrong.validate().unwrap_err(), invalid);
    let mut wrong = source();
    wrong.functions[0].blocks[0].instructions.swap(0, 1);
    assert_eq!(wrong.validate().unwrap_err(), invalid);
    let mut wrong = source();
    wrong.functions[0].blocks[0]
        .instructions
        .push(host(4, READ, 0));
    assert_eq!(wrong.validate().unwrap_err(), invalid);
    let mut wrong = source();
    wrong.functions[0].blocks[0].instructions[0] = host(1, READ, 2);
    assert_eq!(wrong.validate().unwrap_err(), invalid);
}

#[test]
fn external_identity_cannot_escape_the_root_as_data_or_an_internal_argument() {
    let mut wrong = fixture();
    wrong.functions[0].result = ROOT_TYPE;
    assert_eq!(
        wrong.validate().unwrap_err(),
        UnitError::External(ExternalAbiError::InvalidRoot(FunctionId(0)))
    );

    let mut wrong = fixture();
    wrong.exports[0].function = FunctionId(1);
    assert_eq!(
        wrong.validate().unwrap_err(),
        UnitError::External(ExternalAbiError::InvalidRoot(FunctionId(0)))
    );

    let mut wrong = fixture();
    wrong.records[0].fields.push(RecordField {
        name: "ref".into(),
        ty: ROOT_TYPE,
    });
    assert_eq!(
        wrong.validate().unwrap_err(),
        UnitError::Records(RecordError::ReferenceField {
            record: ROOT,
            field: 1
        })
    );

    let invalid_ops = [
        (
            Operation::Copy(ValueId(0)),
            ValidationError::ExternalReferenceEscape,
        ),
        (
            Operation::Literal(handle(ROOT_TYPE, 4)),
            ValidationError::LiteralOutOfRange,
        ),
        (
            Operation::Call {
                function: FunctionId(0),
                arguments: vec![ValueId(0)],
            },
            ValidationError::ExternalReferenceEscape,
        ),
        (
            Operation::Cast {
                value: ValueId(0),
                target: UInt::U32,
            },
            ValidationError::InvalidCast,
        ),
    ];
    for (operation, error) in invalid_ops {
        let mut wrong = fixture();
        wrong.functions[0].blocks[0].instructions.insert(
            0,
            Instruction {
                result: ValueId(88),
                operation,
            },
        );
        assert_eq!(
            wrong.validate().unwrap_err(),
            UnitError::Function {
                function: FunctionId(0),
                error
            }
        );
    }

    let mut wrong = fixture();
    wrong.functions.push(wrong.functions[0].clone());
    assert_eq!(
        wrong.validate().unwrap_err(),
        UnitError::Function {
            function: FunctionId(1),
            error: ValidationError::ExternalReferenceScope,
        }
    );
}

#[test]
fn indexed_root_forwards_the_same_receiver_and_key_with_a_literal_mode() {
    let word = Type::UInt(UInt::U32);
    let build = |mode| {
        let mut f = fixture();
        f.hosts.clear();
        f.abi.capabilities.clear();
        let receiver = (ValueId(0), ROOT_TYPE);
        let key = (ValueId(1), word);
        f.functions = vec![
            Function {
                parameters: vec![ROOT_TYPE, word],
                result: Type::Bool,
                blocks: vec![Block {
                    parameters: vec![receiver, key],
                    instructions: vec![
                        Instruction {
                            result: ValueId(2),
                            operation: Operation::Literal(Value::Bool(mode)),
                        },
                        Instruction {
                            result: ValueId(3),
                            operation: Operation::Call {
                                function: FunctionId(1),
                                arguments: vec![receiver.0, key.0, ValueId(2)],
                            },
                        },
                    ],
                    terminator: Terminator::Return(ValueId(3)),
                }],
            },
            Function {
                parameters: vec![ROOT_TYPE, word, Type::Bool],
                result: Type::Bool,
                blocks: vec![Block {
                    parameters: vec![receiver, key, (ValueId(2), Type::Bool)],
                    instructions: vec![],
                    terminator: Terminator::Return(ValueId(2)),
                }],
            },
        ];
        f
    };
    for mode in [true, false] {
        let unit = build(mode).validate().unwrap();
        assert_eq!(
            unit.execute_with_host(
                FunctionId(0),
                &[
                    handle(ROOT_TYPE, 81),
                    Value::UInt {
                        ty: UInt::U32,
                        value: u32::MAX.into()
                    }
                ],
                100,
                &mut unit.record_storage(),
                &mut Script::default(),
            ),
            Ok(Value::Bool(mode))
        );
    }
    let invalid = UnitError::External(ExternalAbiError::InvalidRoot(FunctionId(0)));
    let mut wrong = build(true);
    wrong.functions[0].blocks[0].terminator = Terminator::Return(ValueId(2));
    assert_eq!(wrong.validate().unwrap_err(), invalid);
    let mut wrong = build(false);
    wrong.functions[0].blocks[0].instructions[0].operation = Operation::Copy(ValueId(1));
    assert_eq!(wrong.validate().unwrap_err(), invalid);
    let mut wrong = build(false);
    let Operation::Call { arguments, .. } =
        &mut wrong.functions[0].blocks[0].instructions[1].operation
    else {
        unreachable!()
    };
    arguments.swap(0, 1);
    assert_eq!(wrong.validate().unwrap_err(), invalid);
    let mut wrong = build(true);
    wrong.exports.push(Export {
        name: "worker".into(),
        function: FunctionId(1),
    });
    assert_eq!(wrong.validate().unwrap_err(), invalid);
    let mut wrong = build(true);
    wrong.functions[1].parameters[0] = ROW_TYPE;
    assert_eq!(wrong.validate().unwrap_err(), invalid);
}

fn delegating_fixture() -> Fixture {
    let mut fixture = fixture();
    let word = Type::UInt(UInt::U32);
    let public = Function {
        parameters: vec![ROOT_TYPE, word, word],
        result: Type::Unit,
        blocks: vec![Block {
            parameters: vec![
                (ValueId(0), ROOT_TYPE),
                (ValueId(1), word),
                (ValueId(2), word),
            ],
            instructions: vec![Instruction {
                result: ValueId(3),
                operation: Operation::Call {
                    function: FunctionId(1),
                    arguments: vec![ValueId(0)],
                },
            }],
            terminator: Terminator::Return(ValueId(3)),
        }],
    };
    fixture.functions.insert(0, public);
    fixture
}

#[test]
fn checked_scalar_entry_can_forward_a_live_handle_to_an_unexported_callee() {
    let unit = delegating_fixture().validate().unwrap();
    let mut host = Script::default();
    let word = |value| Value::UInt {
        ty: UInt::U32,
        value,
    };
    assert_eq!(
        unit.execute_with_host(
            FunctionId(0),
            &[handle(ROOT_TYPE, 81), word(7), word(u32::MAX.into())],
            100,
            &mut unit.record_storage(),
            &mut host,
        ),
        Ok(Value::Unit)
    );
    assert!(host.committed);
    assert_eq!(host.events[0], ("capture_read".into(), 81));

    let mut public_helper = delegating_fixture();
    public_helper.exports.push(Export {
        name: "helper".into(),
        function: FunctionId(1),
    });
    assert_eq!(
        public_helper.validate().unwrap_err(),
        UnitError::Function {
            function: FunctionId(0),
            error: ValidationError::ExternalReferenceEscape,
        },
    );

    let mut wrong_root = delegating_fixture();
    wrong_root.functions[0].parameters[2] = Type::Bool;
    assert_eq!(
        wrong_root.validate().unwrap_err(),
        UnitError::External(ExternalAbiError::InvalidRoot(FunctionId(0))),
    );
}

const MIDDLE: RecordId = RecordId(2);
const MIDDLE_TYPE: Type = Type::External(ExternalType::Record {
    record: MIDDLE,
    access: RO,
});
const MIDDLE_CAPTURE: HostCapabilityId = HostCapabilityId(0);
const NESTED_CAPTURE: HostCapabilityId = HostCapabilityId(1);
const FORWARD_NESTED: HostCapabilityId = HostCapabilityId(2);
const NESTED_SINK: HostCapabilityId = HostCapabilityId(3);

fn nested_fixture() -> Fixture {
    let mut fixture = fixture();
    fixture.records[0].fields = vec![RecordField {
        name: "middle".into(),
        ty: Type::Record(MIDDLE),
    }];
    fixture.records.push(RecordLayout {
        fields: vec![
            RecordField {
                name: "entry".into(),
                ty: Type::Record(ROW),
            },
            RecordField {
                name: "member_scalar".into(),
                ty: Type::UInt(UInt::U32),
            },
        ],
    });
    fixture.functions[0].blocks = vec![Block {
        parameters: vec![(ValueId(0), ROOT_TYPE)],
        instructions: vec![
            host(1, MIDDLE_CAPTURE, 0),
            host(2, NESTED_CAPTURE, 1),
            host(3, FORWARD_NESTED, 2),
            host(4, MIDDLE_CAPTURE, 0),
            host(5, NESTED_CAPTURE, 4),
            host(6, FORWARD_NESTED, 5),
            host(7, NESTED_CAPTURE, 1),
            host(8, FORWARD_NESTED, 7),
        ],
        terminator: Terminator::Return(ValueId(8)),
    }];
    fixture.hosts = [
        ("capture_middle", ROOT_TYPE, MIDDLE_TYPE),
        ("capture_nested", MIDDLE_TYPE, ROW_TYPE),
        ("forward_nested", ROW_TYPE, Type::Unit),
        ("nested_sink", Type::UInt(UInt::U32), Type::Unit),
    ]
    .into_iter()
    .map(|(name, parameter, result)| HostCapability {
        name: name.into(),
        parameters: vec![parameter],
        result,
    })
    .collect();
    fixture.abi.capabilities = [
        (
            MIDDLE_CAPTURE,
            ExternalEffect::CaptureRecord {
                record: ROOT,
                field: 0,
                parent_access: RW,
                access: RO,
            },
        ),
        (
            NESTED_CAPTURE,
            ExternalEffect::CaptureRecord {
                record: MIDDLE,
                field: 0,
                parent_access: RO,
                access: RO,
            },
        ),
        (
            FORWARD_NESTED,
            ExternalEffect::CallU32Field {
                record: ROW,
                field: 0,
                checked_host: NESTED_SINK,
            },
        ),
    ]
    .into_iter()
    .map(|(id, effect)| ExternalCapability { id, effect })
    .collect();
    fixture
}

#[derive(Default)]
struct NestedScript {
    events: Vec<(String, u64)>,
    replaced: bool,
    fail_second_capture: bool,
    forge_nested: bool,
}

impl Host for NestedScript {
    fn call(
        &mut self,
        capability: &HostCapability,
        arguments: &[Value],
    ) -> Result<Value, HostFailure> {
        let [Value::External(input)] = arguments else {
            panic!("expected a live external handle")
        };
        assert_eq!(arguments[0].ty(), capability.parameters[0]);
        self.events.push((capability.name.clone(), input.token()));
        Ok(match capability.name.as_str() {
            "capture_middle" => {
                if self.replaced && self.fail_second_capture {
                    return Err(HostFailure {
                        message: "replacement getter failed".into(),
                    });
                }
                handle(MIDDLE_TYPE, if self.replaced { 21 } else { 20 })
            }
            "capture_nested" => handle(
                if self.forge_nested {
                    MIDDLE_TYPE
                } else {
                    ROW_TYPE
                },
                input.token() * 10,
            ),
            "forward_nested" => {
                self.replaced = true;
                Value::Unit
            }
            _ => panic!("unexpected nested capture effect"),
        })
    }
}

#[test]
fn external_record_captures_keep_the_original_identity_and_repeat_the_lookup() {
    let unit = nested_fixture().validate().unwrap();
    let ordered = [
        ("capture_middle", 81),
        ("capture_nested", 20),
        ("forward_nested", 200),
        ("capture_middle", 81),
        ("capture_nested", 21),
        ("forward_nested", 210),
        ("capture_nested", 20),
        ("forward_nested", 200),
    ];
    let mut captured = NestedScript::default();
    assert_eq!(run(&unit, &mut captured), Ok(Value::Unit));
    assert_eq!(
        captured.events,
        ordered.map(|(name, token)| (name.into(), token))
    );

    let mut rejected = NestedScript {
        fail_second_capture: true,
        ..NestedScript::default()
    };
    assert_eq!(
        run(&unit, &mut rejected),
        Err(ExecutionError::HostFailure {
            capability: MIDDLE_CAPTURE,
            error: HostFailure {
                message: "replacement getter failed".into()
            },
        })
    );
    assert!(rejected.replaced);
    assert_eq!(
        rejected.events,
        ordered[..4]
            .iter()
            .map(|(name, token)| ((*name).into(), *token))
            .collect::<Vec<_>>()
    );

    let mut forged = NestedScript {
        forge_nested: true,
        ..NestedScript::default()
    };
    assert_eq!(
        run(&unit, &mut forged),
        Err(ExecutionError::HostResultShape(NESTED_CAPTURE))
    );
    assert_eq!(forged.events.len(), 2);
    assert!(!forged.replaced);
}

#[test]
fn nested_capture_refuses_scalar_fields_forged_layouts_and_readonly_upgrades() {
    let invalid = UnitError::External(ExternalAbiError::InvalidCapability(NESTED_CAPTURE));
    for field in [1, 9] {
        let mut fixture = nested_fixture();
        fixture.abi.capabilities[1].effect = ExternalEffect::CaptureRecord {
            record: MIDDLE,
            field,
            parent_access: RO,
            access: RO,
        };
        assert_eq!(fixture.validate().unwrap_err(), invalid);
    }

    let mut fixture = nested_fixture();
    fixture.hosts[NESTED_CAPTURE.0].result = MIDDLE_TYPE;
    assert_eq!(fixture.validate().unwrap_err(), invalid);

    let mut fixture = nested_fixture();
    fixture.hosts[NESTED_CAPTURE.0].parameters = vec![ROW_TYPE];
    assert_eq!(fixture.validate().unwrap_err(), invalid);

    let mut fixture = nested_fixture();
    fixture.abi.capabilities[1].effect = ExternalEffect::CaptureRecord {
        record: MIDDLE,
        field: 0,
        parent_access: RO,
        access: RW,
    };
    fixture.hosts[NESTED_CAPTURE.0].result = Type::External(ExternalType::Record {
        record: ROW,
        access: RW,
    });
    assert_eq!(fixture.validate().unwrap_err(), invalid);

    let mut fixture = nested_fixture();
    fixture.records[MIDDLE.0].fields[0].ty = Type::OptionalRecord(ROW);
    assert_eq!(fixture.validate().unwrap_err(), invalid);
}

#[test]
fn observed_host_keeps_exact_checked_unit_result_and_error_nominal() {
    use core_ir::{OptionPayload, ResultPayload, ResultType};
    let layout = |success, error| {
        Type::Result(ResultType::new(
            ResultPayload::Value(success),
            ResultPayload::Value(OptionPayload::Record(error)),
        ))
    };
    let source = || {
        let mut unit = fixture();
        let id = HostCapabilityId(unit.hosts.len());
        let observed = Type::External(ExternalType::U32Observation {
            record: ROW,
            field: 0,
        });
        unit.hosts.push(HostCapability {
            name: "read_handle".into(),
            parameters: vec![ROW_TYPE],
            result: observed,
        });
        unit.abi.capabilities.push(ExternalCapability {
            id,
            effect: ExternalEffect::ReadU32Field {
                record: ROW,
                field: 0,
                access: RO,
            },
        });
        unit.records.push(RecordLayout {
            fields: vec![RecordField {
                name: "name".into(),
                ty: Type::String,
            }],
        });
        let result = layout(OptionPayload::Unit, RecordId(2));
        unit.hosts[SINK.0].result = result;
        unit.hosts[FORWARD.0].parameters = vec![observed];
        unit.hosts[FORWARD.0].result = result;
        unit.abi.capabilities[FORWARD.0].effect =
            ExternalEffect::CallObservedPrimitive { checked_host: SINK };
        unit.functions[0].blocks[1]
            .instructions
            .splice(2.., [host(8, id, 5), host(6, FORWARD, 8)]);
        unit
    };
    source().validate().unwrap();
    let refusal = UnitError::External(ExternalAbiError::InvalidCapability(FORWARD));
    let mut wrong = source();
    wrong.hosts[FORWARD.0].result = layout(OptionPayload::Unit, ROW);
    assert_eq!(wrong.validate().unwrap_err(), refusal);
    let mut wrong = source();
    wrong.records[2].fields[0].name = "other".into();
    assert_eq!(wrong.validate().unwrap_err(), refusal);
    let mut wrong = source();
    for id in [SINK, FORWARD] {
        wrong.hosts[id.0].result = layout(OptionPayload::Bool, RecordId(2));
    }
    assert_eq!(wrong.validate().unwrap_err(), refusal);
}

/// Separate a scalar result checked by the host from observations which
/// may only be compared or forwarded under the original opaque contract.
fn terminal_fixture() -> Fixture {
    let mut f = fixture();
    let receiver = Type::External(ExternalType::Record {
        record: ROOT,
        access: RO,
    });
    let word = Type::UInt(UInt::U32);
    f.records[0].fields[0].ty = Type::Record(ROW);
    f.hosts = vec![
        HostCapability {
            name: "child".into(),
            parameters: vec![receiver],
            result: ROW_TYPE,
        },
        HostCapability {
            name: "last".into(),
            parameters: vec![ROW_TYPE],
            result: word,
        },
    ];
    f.abi.capabilities = vec![
        ExternalCapability {
            id: READ,
            effect: ExternalEffect::CaptureRecord {
                record: ROOT,
                field: 0,
                parent_access: RO,
                access: RO,
            },
        },
        ExternalCapability {
            id: POSITIVE,
            effect: ExternalEffect::FinishU32 {
                record: ROW,
                field: 0,
            },
        },
    ];
    f.functions[0] = Function {
        parameters: vec![receiver],
        result: word,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), receiver)],
            instructions: vec![host(1, READ, 0), host(2, POSITIVE, 1)],
            terminator: Terminator::Return(ValueId(2)),
        }],
    };
    f
}

#[test]
fn only_an_ordered_terminal_checked_scalar_or_silent_unit_can_escape() {
    let invalid = UnitError::External(ExternalAbiError::InvalidRoot(FunctionId(0)));
    let mut f = terminal_fixture();
    f.functions[0].blocks[0].instructions[1] = host(2, POSITIVE, 0);
    assert_eq!(f.validate().unwrap_err(), invalid);
    let mut f = terminal_fixture();
    f.functions[0].blocks[0].instructions.push(host(3, READ, 0));
    assert_eq!(f.validate().unwrap_err(), invalid);
    let mut f = terminal_fixture();
    f.abi.capabilities[1].effect = ExternalEffect::ReadU32Field {
        record: ROW,
        field: 0,
        access: RO,
    };
    assert_eq!(f.validate().unwrap_err(), invalid);
    let mut f = terminal_fixture();
    f.records[1].fields[0].ty = Type::Bool;
    assert_eq!(
        f.validate().unwrap_err(),
        UnitError::External(ExternalAbiError::InvalidCapability(POSITIVE))
    );
    let mut f = terminal_fixture();
    f.functions.push(f.functions[0].clone());
    assert_eq!(
        f.validate().unwrap_err(),
        UnitError::External(ExternalAbiError::InvalidCapability(POSITIVE))
    );
    let mut f = terminal_fixture();
    f.functions[0].result = Type::Unit;
    assert_eq!(f.validate().unwrap_err(), invalid);
    let mut f = terminal_fixture();
    f.hosts.clear();
    f.abi.capabilities.clear();
    f.functions[0].result = Type::Unit;
    f.functions[0].blocks[0].instructions = vec![Instruction {
        result: ValueId(2),
        operation: Operation::Literal(Value::Unit),
    }];
    f.validate().unwrap();
}

#[test]
fn terminal_scalar_has_one_capture_and_a_checked_fresh_result() {
    struct Reads(Vec<u64>, Result<Value, HostFailure>);
    impl Host for Reads {
        fn call(
            &mut self,
            capability: &HostCapability,
            arguments: &[Value],
        ) -> Result<Value, HostFailure> {
            let [Value::External(receiver)] = arguments else {
                panic!("record receiver")
            };
            self.0.push(receiver.token());
            match capability.name.as_str() {
                "child" => Ok(handle(ROW_TYPE, 42)),
                "last" => self.1.clone(),
                _ => panic!("nonprojection effect"),
            }
        }
    }
    let unit = terminal_fixture().validate().unwrap();
    let word = Value::UInt {
        ty: UInt::U32,
        value: u32::MAX.into(),
    };
    let failure = HostFailure {
        message: "late getter".into(),
    };
    for (answer, expected) in [
        (Ok(word.clone()), Ok(word)),
        (
            Ok(Value::Bool(true)),
            Err(ExecutionError::HostResultShape(POSITIVE)),
        ),
        (
            Err(failure.clone()),
            Err(ExecutionError::HostFailure {
                capability: POSITIVE,
                error: failure,
            }),
        ),
    ] {
        let mut host = Reads(vec![], answer);
        let value = handle(
            Type::External(ExternalType::Record {
                record: ROOT,
                access: RO,
            }),
            17,
        );
        assert_eq!(
            unit.execute_with_host(
                FunctionId(0),
                &[value],
                100,
                &mut unit.record_storage(),
                &mut host
            ),
            expected
        );
        assert_eq!(host.0, [17, 42]);
    }
}

fn word_fixture() -> Fixture {
    let mut f = fixture();
    let word = Type::UInt(UInt::U32);
    f.records[0].fields[0].ty = word;
    f.hosts = vec![
        HostCapability {
            name: "load".into(),
            parameters: vec![ROOT_TYPE],
            result: word,
        },
        HostCapability {
            name: "store".into(),
            parameters: vec![ROOT_TYPE, word],
            result: Type::Unit,
        },
    ];
    f.abi.capabilities = vec![
        ExternalCapability {
            id: READ,
            effect: ExternalEffect::LoadWord {
                record: ROOT,
                field: 0,
            },
        },
        ExternalCapability {
            id: POSITIVE,
            effect: ExternalEffect::WriteDataField {
                record: ROOT,
                field: 0,
            },
        },
    ];
    f.functions[0] = Function {
        parameters: vec![ROOT_TYPE, word],
        result: word,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), ROOT_TYPE), (ValueId(1), word)],
            instructions: vec![
                Instruction {
                    result: ValueId(2),
                    operation: Operation::HostCall {
                        capability: POSITIVE,
                        arguments: vec![ValueId(0), ValueId(1)],
                    },
                },
                host(3, READ, 0),
            ],
            terminator: Terminator::Return(ValueId(3)),
        }],
    };
    f
}

#[test]
fn word_exit_must_load_after_a_write_on_the_original_receiver() {
    let invalid = UnitError::External(ExternalAbiError::InvalidRoot(FunctionId(0)));
    for mode in 0..5 {
        let mut f = word_fixture();
        let b = &mut f.functions[0].blocks[0];
        match mode {
            0 => {
                b.instructions.remove(0);
            }
            1 => b.terminator = Terminator::Return(ValueId(1)),
            2 => b.instructions.reverse(),
            3 => b.instructions[1] = host(3, READ, 1),
            _ => {
                f.abi.capabilities[0].effect = ExternalEffect::ReadU32Field {
                    record: ROOT,
                    field: 0,
                    access: RW,
                }
            }
        }
        assert_eq!(f.validate().unwrap_err(), invalid);
    }
    let wrong = UnitError::External(ExternalAbiError::InvalidCapability(READ));
    let mut f = word_fixture();
    f.abi.capabilities[0].effect = ExternalEffect::LoadWord {
        record: ROOT,
        field: usize::MAX,
    };
    assert_eq!(f.validate().unwrap_err(), wrong);
    let mut f = word_fixture();
    f.functions.push(f.functions[0].clone());
    assert_eq!(f.validate().unwrap_err(), wrong);
    let mut f = word_fixture();
    f.functions[0].blocks[0]
        .instructions
        .insert(0, host(4, READ, 0));
    assert_eq!(f.validate().unwrap_err(), wrong);
}

#[test]
fn setter_precedes_the_checked_fresh_load_even_if_it_fails() {
    struct Calls(Vec<String>, Result<Value, HostFailure>, bool);
    impl Host for Calls {
        fn call(
            &mut self,
            capability: &HostCapability,
            args: &[Value],
        ) -> Result<Value, HostFailure> {
            assert_eq!(args[0], handle(ROOT_TYPE, 17));
            self.0.push(capability.name.clone());
            if capability.name == "store" {
                assert_eq!(args[1], word(7));
                if self.2 {
                    return Err(HostFailure {
                        message: "setter".into(),
                    });
                }
                Ok(Value::Unit)
            } else {
                self.1.clone()
            }
        }
    }
    fn word(n: u64) -> Value {
        Value::UInt {
            ty: UInt::U32,
            value: n,
        }
    }
    let unit = word_fixture().validate().unwrap();
    for (throws, observed, expected) in [
        (false, Ok(word(13)), Ok(word(13))),
        (
            false,
            Ok(Value::Bool(false)),
            Err(ExecutionError::HostResultShape(READ)),
        ),
        (
            false,
            Err(HostFailure {
                message: "getter".into(),
            }),
            Err(ExecutionError::HostFailure {
                capability: READ,
                error: HostFailure {
                    message: "getter".into(),
                },
            }),
        ),
        (
            true,
            Ok(word(13)),
            Err(ExecutionError::HostFailure {
                capability: POSITIVE,
                error: HostFailure {
                    message: "setter".into(),
                },
            }),
        ),
    ] {
        let mut host = Calls(vec![], observed, throws);
        assert_eq!(
            unit.execute_with_host(
                FunctionId(0),
                &[handle(ROOT_TYPE, 17), word(7)],
                100,
                &mut unit.record_storage(),
                &mut host
            ),
            expected
        );
        if throws {
            assert_eq!(host.0, ["store"]);
        } else {
            assert_eq!(host.0, ["store", "load"]);
        }
    }
}

fn bool_fixture() -> Fixture {
    let mut f = word_fixture();
    f.records[0].fields[0].ty = Type::Bool;
    f.hosts[0].result = Type::Bool;
    f.hosts[1].parameters[1] = Type::Bool;
    f.abi.capabilities[0].effect = ExternalEffect::LoadBool {
        record: ROOT,
        field: 0,
    };
    let func = &mut f.functions[0];
    func.parameters[1] = Type::Bool;
    func.blocks[0].parameters[1].1 = Type::Bool;
    func.result = Type::Bool;
    f
}

#[test]
fn checked_bool_reads_require_a_unique_matching_receiver_and_result() {
    let wrong = UnitError::External(ExternalAbiError::InvalidCapability(READ));
    for mode in 0..6 {
        let mut f = bool_fixture();
        let block = &mut f.functions[0].blocks[0];
        match mode {
            0 => f.records[0].fields[0].ty = Type::UInt(UInt::U32),
            1 => f.hosts[0].result = Type::UInt(UInt::U32),
            2 => block.instructions[1] = host(3, READ, 1),
            3 => block.terminator = Terminator::Return(ValueId(1)),
            4 => block.instructions.insert(0, host(4, READ, 0)),
            _ => {
                f.abi.capabilities[0].effect = ExternalEffect::LoadWord {
                    record: ROOT,
                    field: 0,
                }
            }
        }
        assert_eq!(f.validate().unwrap_err(), wrong, "case {mode}");
    }
}

#[test]
fn boolean_return_observes_the_setter_and_checks_the_new_value() {
    struct Live(Vec<String>, Value);
    impl Host for Live {
        fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
            self.0.push(cap.name.clone());
            assert_eq!(args[0], handle(ROOT_TYPE, 17));
            if cap.name == "store" {
                assert_eq!(args[1], Value::Bool(true));
                Ok(Value::Unit)
            } else {
                Ok(self.1.clone())
            }
        }
    }
    let unit = bool_fixture().validate().unwrap();
    for (value, want) in [
        (Value::Bool(false), Ok(Value::Bool(false))),
        (Value::Unit, Err(ExecutionError::HostResultShape(READ))),
    ] {
        let mut host = Live(vec![], value);
        assert_eq!(
            unit.execute_with_host(
                FunctionId(0),
                &[handle(ROOT_TYPE, 17), Value::Bool(true)],
                100,
                &mut unit.record_storage(),
                &mut host
            ),
            want
        );
        assert_eq!(host.0, ["store", "load"]);
    }
}

const SHARED_ROOT: Type = Type::External(ExternalType::Record {
    record: ROOT,
    access: RO,
});

fn field_copy_fixture() -> Fixture {
    let mut f = word_fixture();
    f.hosts[0].parameters[0] = SHARED_ROOT;
    f.abi.capabilities[0].effect = ExternalEffect::LoadCopySource {
        record: ROOT,
        field: 0,
    };
    let function = &mut f.functions[0];
    function.parameters[1] = SHARED_ROOT;
    function.result = Type::Unit;
    let b = &mut function.blocks[0];
    b.parameters[1].1 = SHARED_ROOT;
    b.instructions = vec![
        host(2, READ, 1),
        Instruction {
            result: ValueId(3),
            operation: Operation::HostCall {
                capability: POSITIVE,
                arguments: vec![ValueId(0), ValueId(2)],
            },
        },
        Instruction {
            result: ValueId(4),
            operation: Operation::Literal(Value::Unit),
        },
    ];
    b.terminator = Terminator::Return(ValueId(4));
    f
}

#[test]
fn scalar_copy_preserves_read_write_roles_and_single_observation() {
    for mode in 0..7 {
        let mut f = field_copy_fixture();
        let function = &mut f.functions[0];
        let b = &mut function.blocks[0];
        match mode {
            0 => function.parameters[1] = ROOT_TYPE,
            1 => function.parameters[1] = ROW_TYPE,
            2 => b.instructions[0] = host(2, READ, 0),
            3 => {
                b.instructions[1].operation = Operation::HostCall {
                    capability: POSITIVE,
                    arguments: vec![ValueId(1), ValueId(2)],
                }
            }
            4 => b.instructions.insert(0, host(5, READ, 1)),
            5 => b.instructions.swap(0, 1),
            _ => b.terminator = Terminator::Return(ValueId(3)),
        }
        assert_eq!(
            f.validate().unwrap_err(),
            UnitError::External(ExternalAbiError::InvalidRoot(FunctionId(0))),
            "case {mode}"
        );
    }
    let mut f = field_copy_fixture();
    f.hosts[0].parameters[0] = ROOT_TYPE;
    assert_eq!(
        f.validate().unwrap_err(),
        UnitError::External(ExternalAbiError::InvalidCapability(READ))
    );
}

#[test]
fn scalar_copy_interpreter_observes_only_the_source_before_writing() {
    struct Live(Vec<String>, u64, bool);
    impl Host for Live {
        fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
            self.0.push(cap.name.clone());
            let x = Value::UInt {
                ty: UInt::U32,
                value: u32::MAX.into(),
            };
            if cap.name == "load" {
                assert_eq!(args, &[handle(SHARED_ROOT, self.1)]);
                if self.2 {
                    return Err(HostFailure {
                        message: "getter".into(),
                    });
                }
                Ok(x)
            } else {
                assert_eq!(args, &[handle(ROOT_TYPE, 17), x]);
                Ok(Value::Unit)
            }
        }
    }
    let unit = field_copy_fixture().validate().unwrap();
    for source in [17, 19] {
        for throws in [false, true] {
            let mut host = Live(vec![], source, throws);
            let result = unit.execute_with_host(
                FunctionId(0),
                &[handle(ROOT_TYPE, 17), handle(SHARED_ROOT, source)],
                100,
                &mut unit.record_storage(),
                &mut host,
            );
            if throws {
                assert!(matches!(
                    result,
                    Err(ExecutionError::HostFailure {
                        capability: READ,
                        ..
                    })
                ));
                assert_eq!(host.0, ["load"]);
            } else {
                assert_eq!(result, Ok(Value::Unit));
                assert_eq!(host.0, ["load", "store"]);
            }
        }
    }
}
