use core_ir::*;
fn int(ty: UInt, value: u64) -> Value {
    Value::UInt { ty, value }
}
fn instr(id: usize, operation: Operation) -> Instruction {
    Instruction {
        result: ValueId(id),
        operation,
    }
}
fn scalar(
    ty: UInt,
    op: Arithmetic,
    overflow: Overflow,
    profile: PointerWidth,
) -> ValidatedFunction {
    Function {
        parameters: vec![Type::UInt(ty); 2],
        result: Type::UInt(ty),
        blocks: vec![Block {
            parameters: vec![(ValueId(0), Type::UInt(ty)), (ValueId(1), Type::UInt(ty))],
            instructions: vec![instr(
                2,
                Operation::Binary {
                    ty,
                    op,
                    overflow,
                    left: ValueId(0),
                    right: ValueId(1),
                },
            )],
            terminator: Terminator::Return(ValueId(2)),
        }],
    }
    .validate(profile)
    .unwrap()
}
fn trap(op: Arithmetic) -> ExecutionError {
    ExecutionError::Trap(if matches!(op, Arithmetic::Sub) {
        Trap::Underflow
    } else {
        Trap::Overflow
    })
}

#[test]
fn every_byte_pair_matches_native_checked_and_wrapping_arithmetic() {
    for op in [
        Arithmetic::Add,
        Arithmetic::Sub,
        Arithmetic::Mul,
        Arithmetic::Div,
        Arithmetic::Rem,
    ] {
        for mode in [Overflow::Checked, Overflow::Wrapping] {
            let function = scalar(UInt::U8, op, mode, PointerWidth::Bits64);
            for a in 0..=u8::MAX {
                for b in 0..=u8::MAX {
                    let expected = if b == 0 && matches!(op, Arithmetic::Div | Arithmetic::Rem) {
                        Err(ExecutionError::Trap(Trap::DivisionByZero))
                    } else {
                        let n = match (op, mode) {
                            (Arithmetic::Add, Overflow::Checked) => a.checked_add(b),
                            (Arithmetic::Add, Overflow::Wrapping) => Some(a.wrapping_add(b)),
                            (Arithmetic::Sub, Overflow::Checked) => a.checked_sub(b),
                            (Arithmetic::Sub, Overflow::Wrapping) => Some(a.wrapping_sub(b)),
                            (Arithmetic::Mul, Overflow::Checked) => a.checked_mul(b),
                            (Arithmetic::Mul, Overflow::Wrapping) => Some(a.wrapping_mul(b)),
                            (Arithmetic::Div, _) => a.checked_div(b),
                            (Arithmetic::Rem, _) => a.checked_rem(b),
                        };
                        n.map(|n| int(UInt::U8, u64::from(n)))
                            .ok_or_else(|| trap(op))
                    };
                    assert_eq!(
                        function.execute(&[int(UInt::U8, a.into()), int(UInt::U8, b.into())]),
                        expected,
                        "{a} {op:?} {b} {mode:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn full_width_edges_and_seeded_inputs_match_native_u32_and_u64() {
    let edges = [
        0,
        1,
        2,
        255,
        u32::MAX as u64,
        1 << 32,
        (1 << 53) - 1,
        1 << 53,
        (1 << 53) + 1,
        u64::MAX - 1,
        u64::MAX,
    ];
    for (ty, profile, bits) in [
        (UInt::U32, PointerWidth::Bits64, 32),
        (UInt::Usize, PointerWidth::Bits32, 32),
        (UInt::Usize, PointerWidth::Bits64, 64),
    ] {
        let mask = if bits == 32 {
            u32::MAX.into()
        } else {
            u64::MAX
        };
        let mut pairs = vec![];
        for &a in &edges {
            for &b in &edges {
                pairs.push((a & mask, b & mask));
            }
        }
        let mut seed = 0x0123_4567_89ab_cdef_u64;
        for _ in 0..1024 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let a = seed & mask;
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            pairs.push((a, seed & mask));
        }
        for op in [
            Arithmetic::Add,
            Arithmetic::Sub,
            Arithmetic::Mul,
            Arithmetic::Div,
            Arithmetic::Rem,
        ] {
            for mode in [Overflow::Checked, Overflow::Wrapping] {
                let function = scalar(ty, op, mode, profile);
                for &(a, b) in &pairs {
                    let expected = if b == 0 && matches!(op, Arithmetic::Div | Arithmetic::Rem) {
                        Err(ExecutionError::Trap(Trap::DivisionByZero))
                    } else {
                        let checked = match op {
                            Arithmetic::Add => a.checked_add(b),
                            Arithmetic::Sub => a.checked_sub(b),
                            Arithmetic::Mul => a.checked_mul(b),
                            Arithmetic::Div => a.checked_div(b),
                            Arithmetic::Rem => a.checked_rem(b),
                        };
                        let n = if mode == Overflow::Wrapping {
                            Some(match op {
                                Arithmetic::Add => a.wrapping_add(b) & mask,
                                Arithmetic::Sub => a.wrapping_sub(b) & mask,
                                Arithmetic::Mul => a.wrapping_mul(b) & mask,
                                Arithmetic::Div => a / b,
                                Arithmetic::Rem => a % b,
                            })
                        } else {
                            checked.filter(|n| *n <= mask)
                        };
                        n.map(|n| int(ty, n)).ok_or_else(|| trap(op))
                    };
                    assert_eq!(
                        function.execute(&[int(ty, a), int(ty, b)]),
                        expected,
                        "{ty:?}/{profile:?}: {a} {op:?} {b} {mode:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn narrowing_widening_and_same_width_casts_are_exact() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for source in [UInt::U8, UInt::U32, UInt::Usize] {
            for target in [UInt::U8, UInt::U32, UInt::Usize] {
                let function = Function {
                    parameters: vec![Type::UInt(source)],
                    result: Type::UInt(target),
                    blocks: vec![Block {
                        parameters: vec![(ValueId(0), Type::UInt(source))],
                        instructions: vec![instr(
                            1,
                            Operation::Cast {
                                value: ValueId(0),
                                target,
                            },
                        )],
                        terminator: Terminator::Return(ValueId(1)),
                    }],
                }
                .validate(profile)
                .unwrap();
                let max = match (source, profile) {
                    (UInt::U8, _) => 255,
                    (UInt::U32, _) | (UInt::Usize, PointerWidth::Bits32) => u32::MAX.into(),
                    _ => u64::MAX,
                };
                for n in [
                    0,
                    1,
                    255,
                    256,
                    300,
                    u32::MAX.into(),
                    1 << 32,
                    (1 << 53) + 1,
                    u64::MAX,
                ]
                .into_iter()
                .filter(|n| *n <= max)
                {
                    let expected = match (target, profile) {
                        (UInt::U8, _) => u64::from(n as u8),
                        (UInt::U32, _) | (UInt::Usize, PointerWidth::Bits32) => u64::from(n as u32),
                        _ => n,
                    };
                    assert_eq!(
                        function.execute(&[int(source, n)]),
                        Ok(int(target, expected))
                    );
                }
            }
        }
    }
}

#[test]
fn booleans_comparisons_copy_and_not_preserve_types() {
    for ty in [
        Type::Unit,
        Type::Bool,
        Type::I32,
        Type::F64,
        Type::UInt(UInt::U8),
        Type::UInt(UInt::U32),
        Type::UInt(UInt::Usize),
    ] {
        for op in [
            Comparison::Equal,
            Comparison::NotEqual,
            Comparison::Less,
            Comparison::LessEqual,
            Comparison::Greater,
            Comparison::GreaterEqual,
        ] {
            if matches!(ty, Type::Unit | Type::Bool)
                && !matches!(op, Comparison::Equal | Comparison::NotEqual)
            {
                continue;
            }
            let function = Function {
                parameters: vec![ty; 2],
                result: Type::Bool,
                blocks: vec![Block {
                    parameters: vec![(ValueId(0), ty), (ValueId(1), ty)],
                    instructions: vec![
                        instr(
                            2,
                            Operation::Compare {
                                ty,
                                op,
                                left: ValueId(0),
                                right: ValueId(1),
                            },
                        ),
                        instr(3, Operation::Copy(ValueId(2))),
                        instr(4, Operation::Not(ValueId(3))),
                    ],
                    terminator: Terminator::Return(ValueId(4)),
                }],
            }
            .validate(PointerWidth::Bits64)
            .unwrap();
            let (a, b) = match ty {
                Type::Array { .. }
                | Type::ByteSlice
                | Type::Str
                | Type::String
                | Type::Vector(_)
                | Type::OptionalRecord(_)
                | Type::Option(_)
                | Type::Result(_)
                | Type::OptionalWireRecord(_)
                | Type::WireRecord(_)
                | Type::WireVector(_)
                | Type::Enum(_)
                | Type::Record(_)
                | Type::External(_)
                | Type::RecordRef { .. } => {
                    unreachable!("scalar-only test table")
                }
                Type::Unit => (Value::Unit, Value::Unit),
                Type::Bool => (Value::Bool(false), Value::Bool(true)),
                Type::UInt(ty) => (int(ty, 1), int(ty, 2)),
                Type::I32 => (Value::I32(-1), Value::I32(0)),
                Type::F64 => (
                    Value::F64((-0.5_f64).to_bits()),
                    Value::F64(0.0_f64.to_bits()),
                ),
            };
            let expected = if ty == Type::Unit {
                matches!(op, Comparison::NotEqual)
            } else {
                matches!(
                    op,
                    Comparison::Equal | Comparison::Greater | Comparison::GreaterEqual
                )
            };
            assert_eq!(function.execute(&[a, b]), Ok(Value::Bool(expected)));
        }
    }
}
