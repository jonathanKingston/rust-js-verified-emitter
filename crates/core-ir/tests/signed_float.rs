use core_ir::*;

fn expr(args: &[Type], result: Type, operation: Operation) -> Function {
    let id = ValueId(args.len());
    Function {
        parameters: args.to_vec(),
        result,
        blocks: vec![Block {
            parameters: args
                .iter()
                .enumerate()
                .map(|(i, ty)| (ValueId(i), *ty))
                .collect(),
            instructions: vec![Instruction {
                result: id,
                operation,
            }],
            terminator: Terminator::Return(id),
        }],
    }
}

fn float(x: f64) -> Value {
    Value::F64(x.to_bits())
}

#[test]
fn signed_order_and_ieee_comparisons_use_values_instead_of_bits() {
    let compare = |ty, op| Operation::Compare {
        ty,
        op,
        left: ValueId(0),
        right: ValueId(1),
    };
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        assert_ne!(float(-0.0), float(0.0));
        for (ty, op, a, b, expected) in [
            (
                Type::I32,
                Comparison::Less,
                Value::I32(-1),
                Value::I32(0),
                true,
            ),
            (Type::F64, Comparison::Equal, float(-0.0), float(0.0), true),
            (
                Type::F64,
                Comparison::NotEqual,
                float(f64::NAN),
                float(f64::NAN),
                true,
            ),
            (
                Type::F64,
                Comparison::LessEqual,
                float(f64::NAN),
                float(f64::INFINITY),
                false,
            ),
        ] {
            let f = expr(&[ty, ty], Type::Bool, compare(ty, op))
                .validate(profile)
                .unwrap();
            assert_eq!(f.execute(&[a, b]), Ok(Value::Bool(expected)));
            assert!(matches!(
                expr(&[ty, Type::UInt(UInt::U32)], Type::Bool, compare(ty, op)).validate(profile),
                Err(ValidationError::TypeMismatch { .. })
            ));
        }
    }
}

#[test]
fn checked_i32_preserves_trap_causes_and_refuses_wrong_widths() {
    use Arithmetic::*;
    let (left, right) = (ValueId(0), ValueId(1));
    let signed = Type::I32;
    let binary = |op| Operation::Numeric(Numeric::CheckedI32 { op, left, right });
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for (op, a, b, expected) in [
            (Add, i32::MAX, 1, Err(Trap::Overflow)),
            (Sub, i32::MIN, 1, Err(Trap::Overflow)),
            (Sub, 0, i32::MIN, Err(Trap::Overflow)),
            (Mul, i32::MAX, i32::MAX, Err(Trap::Overflow)),
            (Mul, -65536, 32768, Ok(i32::MIN)),
            (Mul, 65536, 32768, Err(Trap::Overflow)),
            (Div, i32::MIN, -1, Err(Trap::Overflow)),
            (Rem, i32::MIN, -1, Err(Trap::Overflow)),
            (Div, i32::MIN, 0, Err(Trap::DivisionByZero)),
            (Rem, i32::MIN, 0, Err(Trap::DivisionByZero)),
            (Rem, -7, 3, Ok(-1)),
            (Div, -7, 3, Ok(-2)),
        ] {
            let f = expr(&[signed, signed], signed, binary(op))
                .validate(profile)
                .unwrap();
            assert_eq!(
                f.execute(&[Value::I32(a), Value::I32(b)]),
                expected.map(Value::I32).map_err(ExecutionError::Trap)
            );
            for ty in [
                Type::UInt(UInt::U32),
                Type::UInt(UInt::Usize),
                Type::F64,
                Type::Bool,
            ] {
                assert!(matches!(
                    expr(&[signed, ty], signed, binary(op)).validate(profile),
                    Err(ValidationError::TypeMismatch { .. })
                ));
            }
        }
        for (source, target) in [
            (Type::UInt(UInt::Usize), signed),
            (signed, Type::UInt(UInt::U8)),
            (signed, Type::Bool),
        ] {
            let cast = Operation::Numeric(Numeric::Cast {
                value: left,
                target,
            });
            assert!(matches!(
                expr(&[source], target, cast).validate(profile),
                Err(ValidationError::InvalidCast)
            ));
        }
        let shift = Operation::Numeric(Numeric::SignedWord {
            op: WordOp::Shr,
            left,
            right,
        });
        let f = expr(&[signed, signed], signed, shift)
            .validate(profile)
            .unwrap();
        for n in [-1, 32, i32::MIN] {
            assert_eq!(
                f.execute(&[Value::I32(-10), Value::I32(n)]),
                Err(ExecutionError::Trap(Trap::Overflow))
            );
        }
        assert_eq!(
            f.execute(&[Value::I32(-10), Value::I32(31)]),
            Ok(Value::I32(-1))
        );
    }
}

#[test]
fn binary64_traps_are_not_integer_traps_and_casts_are_saturating() {
    let (left, right) = (ValueId(0), ValueId(1));
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let binary = |op| Operation::Numeric(Numeric::Float64 { op, left, right });
        let div = expr(&[Type::F64, Type::F64], Type::F64, binary(Arithmetic::Div))
            .validate(profile)
            .unwrap();
        assert_eq!(
            div.execute(&[float(1.), float(-0.)]),
            Ok(float(f64::NEG_INFINITY))
        );
        assert_eq!(div.execute(&[float(-0.), float(-1.)]), Ok(float(0.)));
        assert!(
            matches!(div.execute(&[float(0.),float(0.)]),Ok(Value::F64(bits)) if f64::from_bits(bits).is_nan())
        );
        assert!(matches!(
            expr(&[Type::F64, Type::I32], Type::F64, binary(Arithmetic::Add)).validate(profile),
            Err(ValidationError::TypeMismatch { .. })
        ));
        let cast = |target| {
            expr(
                &[Type::F64],
                target,
                Operation::Numeric(Numeric::Saturate {
                    value: left,
                    target,
                }),
            )
            .validate(profile)
        };
        let signed = cast(Type::I32).unwrap();
        let unsigned = cast(Type::UInt(UInt::U32)).unwrap();
        for (input, i, u) in [
            (f64::NAN, 0, 0),
            (f64::NEG_INFINITY, i32::MIN, 0),
            (f64::INFINITY, i32::MAX, u32::MAX),
            (4294967295.99, i32::MAX, u32::MAX),
            (-3.9, -3, 0),
            (-0.0, 0, 0),
            (3.9, 3, 3),
        ] {
            assert_eq!(signed.execute(&[float(input)]), Ok(Value::I32(i)));
            assert_eq!(
                unsigned.execute(&[float(input)]),
                Ok(Value::UInt {
                    ty: UInt::U32,
                    value: u.into()
                })
            );
        }
        for bad in [
            Type::UInt(UInt::U8),
            Type::UInt(UInt::Usize),
            Type::Bool,
            Type::F64,
        ] {
            assert!(matches!(cast(bad), Err(ValidationError::InvalidCast)));
        }
    }
}
