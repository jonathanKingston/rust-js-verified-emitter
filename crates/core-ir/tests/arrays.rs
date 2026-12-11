//! Handbuilt Core arrays: no source frontend, JavaScript ABI or timing claims.
use core_ir::*;
fn v(n: usize) -> ValueId {
    ValueId(n)
}
fn i(n: usize, operation: Operation) -> Instruction {
    Instruction {
        result: v(n),
        operation,
    }
}
fn t(element: UInt, length: u64) -> Type {
    Type::Array { element, length }
}
fn u(ty: UInt, value: u64) -> Value {
    Value::UInt { ty, value }
}
fn array(element: UInt, values: &[u64]) -> Value {
    Value::array(element, values.iter().map(|&n| u(element, n)).collect())
}
fn function(
    parameters: Vec<Type>,
    result: Type,
    instructions: Vec<Instruction>,
    returned: usize,
) -> Function {
    Function {
        blocks: vec![Block {
            parameters: parameters
                .iter()
                .enumerate()
                .map(|(n, &ty)| (v(n), ty))
                .collect(),
            instructions,
            terminator: Terminator::Return(v(returned)),
        }],
        parameters,
        result,
    }
}
fn max(element: UInt, profile: PointerWidth) -> u64 {
    match (element, profile) {
        (UInt::U8, _) => 255,
        (UInt::U32, _) | (UInt::Usize, PointerWidth::Bits32) => u32::MAX.into(),
        _ => u64::MAX,
    }
}
fn admitted(f: Function, profile: PointerWidth) -> ValidatedFunction {
    f.validate(profile).unwrap()
}
fn usize_type() -> Type {
    Type::UInt(UInt::Usize)
}
#[test]
fn literals_lengths_and_empty_arrays_cover_each_unsigned_width_and_profile() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for element in [UInt::U8, UInt::U32, UInt::Usize] {
            let maximum = max(element, profile);
            let f = admitted(
                function(
                    vec![],
                    t(element, 3),
                    vec![
                        i(0, Operation::Literal(u(element, 0))),
                        i(1, Operation::Literal(u(element, 1))),
                        i(2, Operation::Literal(u(element, maximum))),
                        i(
                            3,
                            Operation::Array {
                                element,
                                values: vec![v(0), v(1), v(2)],
                            },
                        ),
                    ],
                    3,
                ),
                profile,
            );
            assert_eq!(f.execute(&[]), Ok(array(element, &[0, 1, maximum])));
            assert_eq!(f.value_type(BlockId(0), v(3)), Some(t(element, 3)));
            let len = admitted(
                function(
                    vec![t(element, 3)],
                    usize_type(),
                    vec![i(1, Operation::ArrayLength(v(0)))],
                    1,
                ),
                profile,
            );
            assert_eq!(
                len.execute(&[array(element, &[0, 1, maximum])]),
                Ok(u(UInt::Usize, 3))
            );
            let empty = admitted(
                function(
                    vec![],
                    usize_type(),
                    vec![
                        i(
                            0,
                            Operation::Array {
                                element,
                                values: vec![],
                            },
                        ),
                        i(1, Operation::ArrayLength(v(0))),
                    ],
                    1,
                ),
                profile,
            );
            assert_eq!(empty.execute(&[]), Ok(u(UInt::Usize, 0)));
        }
    }
}
#[test]
fn checked_get_setcopy_and_copy_preserve_independent_values() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for element in [UInt::U8, UInt::U32, UInt::Usize] {
            let maximum = max(element, profile);
            let original = array(element, &[0, 1, maximum]);
            let get = admitted(
                function(
                    vec![t(element, 3), usize_type()],
                    Type::UInt(element),
                    vec![i(
                        2,
                        Operation::ArrayGet {
                            array: v(0),
                            index: v(1),
                        },
                    )],
                    2,
                ),
                profile,
            );
            let raw = function(
                vec![t(element, 3), usize_type(), Type::UInt(element)],
                t(element, 3),
                vec![
                    i(3, Operation::Copy(v(0))),
                    i(
                        4,
                        Operation::ArraySetCopy {
                            array: v(3),
                            index: v(1),
                            value: v(2),
                        },
                    ),
                ],
                4,
            );
            let set = admitted(raw.clone(), profile);
            let mut returned_original = raw;
            returned_original.blocks[0].terminator = Terminator::Return(v(3));
            let returned_original = admitted(returned_original, profile);
            for index in 0..3 {
                assert_eq!(
                    get.execute(&[original.clone(), u(UInt::Usize, index)]),
                    Ok(u(element, [0, 1, maximum][index as usize]))
                );
                let arguments = [original.clone(), u(UInt::Usize, index), u(element, 7)];
                let mut native = vec![0, 1, maximum];
                native[index as usize] = 7;
                assert_eq!(set.execute(&arguments), Ok(array(element, &native)));
                assert_eq!(returned_original.execute(&arguments), Ok(original.clone()));
                assert_eq!(original, array(element, &[0, 1, maximum]));
            }
            let Value::Array(value) = &original else {
                unreachable!()
            };
            assert_eq!(value.length(), 3);
            assert_eq!(value.element_type(), element);
            assert_eq!(
                value.elements(),
                &[u(element, 0), u(element, 1), u(element, maximum)]
            );
        }
    }
}
#[test]
fn full_width_bounds_trap_before_host_conversion_even_for_unused_setcopy() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let mut indices = vec![3, u32::MAX.into()];
        if profile == PointerWidth::Bits64 {
            indices.extend([1 << 32, (1 << 53) - 1, 1 << 53, (1 << 53) + 1, u64::MAX]);
        }
        for length in [0, 3] {
            let get = admitted(
                function(
                    vec![t(UInt::U8, length), usize_type()],
                    Type::UInt(UInt::U8),
                    vec![i(
                        2,
                        Operation::ArrayGet {
                            array: v(0),
                            index: v(1),
                        },
                    )],
                    2,
                ),
                profile,
            );
            let set = admitted(
                function(
                    vec![t(UInt::U8, length), usize_type(), Type::UInt(UInt::U8)],
                    t(UInt::U8, length),
                    vec![i(
                        3,
                        Operation::ArraySetCopy {
                            array: v(0),
                            index: v(1),
                            value: v(2),
                        },
                    )],
                    0,
                ),
                profile,
            );
            let original = if length == 0 {
                array(UInt::U8, &[])
            } else {
                array(UInt::U8, &[0, 1, 2])
            };
            for index in indices.iter().copied().chain((length == 0).then_some(0)) {
                let expected = Err(ExecutionError::Trap(Trap::IndexOutOfBounds));
                assert_eq!(
                    get.execute(&[original.clone(), u(UInt::Usize, index)]),
                    expected
                );
                assert_eq!(
                    set.execute(&[original.clone(), u(UInt::Usize, index), u(UInt::U8, 255)]),
                    expected
                );
            }
            assert_eq!(
                original,
                if length == 0 {
                    array(UInt::U8, &[])
                } else {
                    array(UInt::U8, &[0, 1, 2])
                }
            );
        }
    }
}
#[test]
fn raw_argument_arrays_require_exact_element_shape_length_and_profile_ranges() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let f = admitted(
            function(vec![t(UInt::U8, 2)], t(UInt::U8, 2), vec![], 0),
            profile,
        );
        for bad in [
            Value::array(UInt::U8, vec![u(UInt::U8, 1), u(UInt::U32, 2)]),
            Value::array(UInt::U8, vec![Value::Bool(false), u(UInt::U8, 1)]),
            Value::array(UInt::U8, vec![array(UInt::U8, &[1]), u(UInt::U8, 1)]),
            Value::array(
                UInt::U8,
                vec![Value::record(RecordId(0), vec![]), u(UInt::U8, 1)],
            ),
        ] {
            assert_eq!(
                f.execute(&[bad]),
                Err(ExecutionError::ArgumentShape { index: 0 })
            );
        }
        assert_eq!(
            f.execute(&[array(UInt::U8, &[0, 256])]),
            Err(ExecutionError::ArgumentOutOfRange { index: 0 })
        );
        for bad in [array(UInt::U8, &[0]), array(UInt::U32, &[0, 1])] {
            assert!(matches!(
                f.execute(&[bad]),
                Err(ExecutionError::ArgumentType { index: 0, .. })
            ));
        }
        let size = admitted(
            function(vec![t(UInt::Usize, 1)], t(UInt::Usize, 1), vec![], 0),
            profile,
        );
        if profile == PointerWidth::Bits32 {
            assert_eq!(
                size.execute(&[array(UInt::Usize, &[1 << 32])]),
                Err(ExecutionError::ArgumentOutOfRange { index: 0 })
            );
        } else {
            assert_eq!(
                size.execute(&[array(UInt::Usize, &[u64::MAX])]),
                Ok(array(UInt::Usize, &[u64::MAX]))
            );
        }
    }
}
#[test]
fn declared_lengths_fit_target_usize_in_signatures_and_unreachable_blocks() {
    let bad = t(UInt::U8, 1 << 32);
    assert_eq!(
        function(vec![bad], bad, vec![], 0)
            .validate(PointerWidth::Bits32)
            .unwrap_err(),
        ValidationError::ArrayLengthOutOfRange(1 << 32)
    );
    let f = function(
        vec![t(UInt::U8, u64::MAX)],
        t(UInt::U8, u64::MAX),
        vec![],
        0,
    );
    assert!(f.validate(PointerWidth::Bits64).is_ok());
    let f = function(
        vec![t(UInt::U8, u32::MAX.into())],
        t(UInt::U8, u32::MAX.into()),
        vec![],
        0,
    );
    assert!(f.validate(PointerWidth::Bits32).is_ok());
    let mut f = function(
        vec![],
        Type::Unit,
        vec![i(1, Operation::Literal(Value::Unit))],
        1,
    );
    f.blocks.push(Block {
        parameters: vec![(v(10), bad)],
        instructions: vec![i(11, Operation::Literal(Value::Unit))],
        terminator: Terminator::Return(v(11)),
    });
    assert_eq!(
        f.validate(PointerWidth::Bits32).unwrap_err(),
        ValidationError::ArrayLengthOutOfRange(1 << 32)
    );
}
#[test]
fn invalid_array_operations_refuse_in_live_and_dead_blocks() {
    let byte_array = t(UInt::U8, 1);
    let cases = vec![
        (vec![Type::UInt(UInt::U32)], Operation::ArrayLength(v(0))),
        (
            vec![byte_array, Type::UInt(UInt::U32)],
            Operation::ArrayGet {
                array: v(0),
                index: v(1),
            },
        ),
        (
            vec![byte_array, usize_type(), Type::UInt(UInt::U32)],
            Operation::ArraySetCopy {
                array: v(0),
                index: v(1),
                value: v(2),
            },
        ),
        (
            vec![Type::UInt(UInt::U32)],
            Operation::Array {
                element: UInt::U8,
                values: vec![v(0)],
            },
        ),
        (
            vec![byte_array],
            Operation::Cast {
                value: v(0),
                target: UInt::U8,
            },
        ),
        (
            vec![byte_array],
            Operation::Compare {
                ty: byte_array,
                op: Comparison::Equal,
                left: v(0),
                right: v(0),
            },
        ),
        (vec![], Operation::Literal(array(UInt::U8, &[1]))),
    ];
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for (parameters, operation) in &cases {
            let raw = function(
                parameters.clone(),
                Type::Unit,
                vec![
                    i(100, operation.clone()),
                    i(101, Operation::Literal(Value::Unit)),
                ],
                101,
            );
            assert!(raw.clone().validate(profile).is_err());
            let mut dead = function(
                vec![],
                Type::Unit,
                vec![i(200, Operation::Literal(Value::Unit))],
                200,
            );
            dead.blocks.push(raw.blocks[0].clone());
            assert!(dead.validate(profile).is_err());
        }
    }
}
#[test]
fn calls_and_simultaneous_cyclic_edges_preserve_array_values() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let a = t(UInt::Usize, 2);
        let mut caller = function(
            vec![a, usize_type(), usize_type()],
            a,
            vec![i(
                3,
                Operation::Call {
                    function: FunctionId(1),
                    arguments: vec![v(0), v(1), v(2)],
                },
            )],
            3,
        );
        caller.blocks[0].terminator = Terminator::Jump(Edge {
            target: BlockId(1),
            arguments: vec![v(3)],
        });
        caller.blocks.push(Block {
            parameters: vec![(v(4), a)],
            instructions: vec![i(5, Operation::Copy(v(4)))],
            terminator: Terminator::Return(v(5)),
        });
        let callee = function(
            vec![a, usize_type(), usize_type()],
            a,
            vec![i(
                3,
                Operation::ArraySetCopy {
                    array: v(0),
                    index: v(1),
                    value: v(2),
                },
            )],
            3,
        );
        let unit = CompilationUnit::validate(
            vec![caller, callee],
            vec![Export {
                name: "run".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
        )
        .unwrap();
        let maximum = max(UInt::Usize, profile);
        let original = array(UInt::Usize, &[maximum, 0]);
        assert_eq!(
            unit.execute(
                FunctionId(0),
                &[original.clone(), u(UInt::Usize, 1), u(UInt::Usize, maximum)],
                100
            ),
            Ok(array(UInt::Usize, &[maximum, maximum]))
        );
        assert_eq!(original, array(UInt::Usize, &[maximum, 0]));
        let mut cycle = function(
            vec![a, a, Type::UInt(UInt::U32)],
            usize_type(),
            vec![
                i(3, Operation::Literal(u(UInt::U32, 0))),
                i(
                    4,
                    Operation::Compare {
                        ty: Type::UInt(UInt::U32),
                        op: Comparison::Greater,
                        left: v(2),
                        right: v(3),
                    },
                ),
            ],
            0,
        );
        cycle.blocks[0].terminator = Terminator::Branch {
            condition: v(4),
            yes: Edge {
                target: BlockId(1),
                arguments: vec![v(0), v(1), v(2)],
            },
            no: Edge {
                target: BlockId(2),
                arguments: vec![v(0)],
            },
        };
        cycle.blocks.extend([
            Block {
                parameters: vec![(v(10), a), (v(11), a), (v(12), Type::UInt(UInt::U32))],
                instructions: vec![
                    i(13, Operation::Literal(u(UInt::U32, 1))),
                    i(
                        14,
                        Operation::Binary {
                            ty: UInt::U32,
                            op: Arithmetic::Sub,
                            overflow: Overflow::Checked,
                            left: v(12),
                            right: v(13),
                        },
                    ),
                ],
                terminator: Terminator::Jump(Edge {
                    target: BlockId(0),
                    arguments: vec![v(11), v(10), v(14)],
                }),
            },
            Block {
                parameters: vec![(v(20), a)],
                instructions: vec![
                    i(21, Operation::Literal(u(UInt::Usize, 0))),
                    i(
                        22,
                        Operation::ArrayGet {
                            array: v(20),
                            index: v(21),
                        },
                    ),
                ],
                terminator: Terminator::Return(v(22)),
            },
        ]);
        let cycle = admitted(cycle, profile);
        for count in 0..8 {
            assert_eq!(
                cycle.execute_with_fuel(
                    &[
                        array(UInt::Usize, &[0, 1]),
                        original.clone(),
                        u(UInt::U32, count)
                    ],
                    100
                ),
                Ok(u(UInt::Usize, if count % 2 == 0 { 0 } else { maximum }))
            );
        }
    }
}
#[test]
fn bounds_traps_after_record_writes_keep_prior_effects_and_skip_later_writes() {
    for set in [false, true] {
        for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
            let a = t(UInt::U8, 1);
            let rw = Type::RecordRef {
                record: RecordId(0),
                access: RecordAccess::ReadWrite,
            };
            let caller = function(
                vec![rw, a, usize_type()],
                Type::Unit,
                vec![
                    i(3, Operation::Literal(u(UInt::U32, 7))),
                    i(
                        4,
                        Operation::RecordWrite {
                            record: v(0),
                            field: 0,
                            value: v(3),
                        },
                    ),
                    i(
                        5,
                        Operation::Call {
                            function: FunctionId(1),
                            arguments: vec![v(1), v(2)],
                        },
                    ),
                    i(6, Operation::Literal(u(UInt::U32, 9))),
                    i(
                        7,
                        Operation::RecordWrite {
                            record: v(0),
                            field: 0,
                            value: v(6),
                        },
                    ),
                ],
                7,
            );
            let access = if set {
                Operation::ArraySetCopy {
                    array: v(0),
                    index: v(1),
                    value: v(2),
                }
            } else {
                Operation::ArrayGet {
                    array: v(0),
                    index: v(1),
                }
            };
            let callee = function(
                vec![a, usize_type()],
                Type::Unit,
                vec![
                    i(2, Operation::Literal(u(UInt::U8, 8))),
                    i(3, access),
                    i(4, Operation::Literal(Value::Unit)),
                ],
                4,
            );
            let unit = CompilationUnit::validate_with_records(
                vec![caller, callee],
                vec![Export {
                    name: "run".into(),
                    function: FunctionId(0),
                }],
                Boundary::CheckedRustScalars,
                profile,
                vec![RecordLayout {
                    fields: vec![RecordField {
                        name: "count".into(),
                        ty: Type::UInt(UInt::U32),
                    }],
                }],
            )
            .unwrap();
            let mut storage = unit.record_storage();
            let handle = storage
                .allocate(RecordId(0), vec![u(UInt::U32, 1)], RecordAccess::ReadWrite)
                .unwrap();
            let original = array(UInt::U8, &[4]);
            assert_eq!(
                unit.execute_in_storage(
                    FunctionId(0),
                    &[
                        Value::RecordRef(handle.clone()),
                        original.clone(),
                        u(UInt::Usize, 1)
                    ],
                    100,
                    &mut storage
                ),
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
            );
            assert_eq!(storage.read_scalar(&handle, 0).unwrap(), u(UInt::U32, 7));
            assert_eq!(
                unit.execute_in_storage(
                    FunctionId(0),
                    &[
                        Value::RecordRef(handle.clone()),
                        original.clone(),
                        u(UInt::Usize, 0)
                    ],
                    100,
                    &mut storage
                ),
                Ok(Value::Unit)
            );
            assert_eq!(storage.read_scalar(&handle, 0).unwrap(), u(UInt::U32, 9));
            assert_eq!(original, array(UInt::U8, &[4]));
            assert_eq!(
                unit.execute_in_storage(
                    FunctionId(0),
                    &[
                        Value::RecordRef(handle.clone()),
                        array(UInt::U8, &[256]),
                        u(UInt::Usize, 0)
                    ],
                    100,
                    &mut storage
                ),
                Err(ExecutionError::ArgumentOutOfRange { index: 1 })
            );
            assert_eq!(storage.read_scalar(&handle, 0).unwrap(), u(UInt::U32, 9));
        }
    }
}
#[test]
fn array_record_fields_are_explicitly_forbidden_and_storage_remains_narrow() {
    let raw = function(
        vec![],
        Type::Unit,
        vec![i(0, Operation::Literal(Value::Unit))],
        0,
    );
    let error = CompilationUnit::validate_with_records(
        vec![raw],
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        vec![RecordLayout {
            fields: vec![RecordField {
                name: "array".into(),
                ty: t(UInt::U8, 1),
            }],
        }],
    )
    .unwrap_err();
    assert_eq!(
        error,
        UnitError::Records(RecordError::ArrayField {
            record: RecordId(0),
            field: 0
        })
    );
}
