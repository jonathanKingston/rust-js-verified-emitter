use core_ir::*;
#[path = "support/calls.rs"]
mod fixtures;
fn unit(functions: Vec<Function>, profile: PointerWidth) -> Result<CompilationUnit, UnitError> {
    CompilationUnit::validate(
        functions,
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        profile,
    )
}
fn value(n: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: n.into(),
    }
}
#[test]
fn calls_transfer_saved_arguments_unit_results_and_first_errors() {
    let u = unit(fixtures::chain(), PointerWidth::Bits64).unwrap();
    for a in [0u32, 1, 7, u32::MAX] {
        for b in [0u32, 1, 9, u32::MAX] {
            let expected = b
                .checked_sub(a)
                .ok_or(ExecutionError::Trap(Trap::Underflow))
                .and_then(|n| {
                    n.checked_add(1)
                        .map(|_| value(n))
                        .ok_or(ExecutionError::Trap(Trap::Overflow))
                });
            assert_eq!(
                u.execute(FunctionId(0), &[value(a), value(b)], 100),
                expected
            );
        }
    }
    assert!(matches!(
        u.functions()[0].execute(&[value(0), value(1)]),
        Err(ExecutionError::CallContextRequired(FunctionId(1)))
    ));
    assert!(matches!(
        u.functions()[0].ir().clone().validate(PointerWidth::Bits64),
        Err(ValidationError::UnknownFunction(FunctionId(1)))
    ));
    assert!(matches!(
        u.execute(FunctionId(99), &[], 100),
        Err(ExecutionError::UnknownFunction(FunctionId(99)))
    ));
    assert!(matches!(
        u.execute(FunctionId(0), &[Value::Bool(false), value(0)], 0),
        Err(ExecutionError::ArgumentType { index: 0, .. })
    ));
}
#[test]
fn recursive_and_mutually_recursive_calls_keep_frames_separate() {
    let tri = unit(fixtures::triangular(), PointerWidth::Bits64).unwrap();
    for n in [0u32, 1, 2, 7, 31, 100] {
        assert_eq!(
            tri.execute(FunctionId(0), &[value(n)], 2000),
            Ok(value(n * (n + 1) / 2))
        );
    }
    let parity = unit(fixtures::parity(), PointerWidth::Bits64).unwrap();
    for n in 0..32 {
        for which in 0..2 {
            assert_eq!(
                parity.execute(FunctionId(which), &[value(n)], 1000),
                Ok(Value::Bool(n % 2 == which as u32))
            );
        }
    }
    let endless = unit(fixtures::endless(), PointerWidth::Bits64).unwrap();
    assert_eq!(
        endless.execute(FunctionId(0), &[], 4096),
        Err(ExecutionError::StepLimit)
    );
    assert_eq!(
        tri.execute(FunctionId(0), &[value(0)], 0),
        Err(ExecutionError::StepLimit)
    );
}
#[test]
fn signatures_and_all_bodies_are_checked_against_the_actual_closed_unit() {
    for mutation in 0..7 {
        let mut fs = fixtures::chain();
        match mutation {
            0 => {
                if let Operation::Call { function, .. } =
                    &mut fs[0].blocks[0].instructions[0].operation
                {
                    *function = FunctionId(99)
                }
            }
            1 => {
                if let Operation::Call { arguments, .. } =
                    &mut fs[0].blocks[0].instructions[0].operation
                {
                    arguments.pop();
                }
            }
            2 => {
                if let Operation::Call { arguments, .. } =
                    &mut fs[0].blocks[0].instructions[0].operation
                {
                    arguments[0] = ValueId(99)
                }
            }
            3 => {
                if let Operation::Call { arguments, .. } =
                    &mut fs[0].blocks[0].instructions[2].operation
                {
                    arguments[0] = ValueId(2)
                }
            }
            4 => fs[0].result = Type::Bool,
            5 => fs[3].blocks[0].terminator = Terminator::Return(ValueId(99)),
            _ => {
                let mut unreachable = fixtures::endless().remove(0).blocks.remove(0);
                if let Operation::Call { function, .. } = &mut unreachable.instructions[0].operation
                {
                    *function = FunctionId(99)
                };
                unreachable.instructions[0].result = ValueId(99);
                unreachable.terminator = Terminator::Return(ValueId(99));
                fs[0].blocks.push(unreachable);
            }
        }
        assert!(
            unit(fs, PointerWidth::Bits64).is_err(),
            "mutation {mutation}"
        );
    }
    let mut fs = fixtures::chain();
    let mut bad = fixtures::endless().remove(0);
    if let Operation::Call { function, .. } = &mut bad.blocks[0].instructions[0].operation {
        *function = FunctionId(99)
    };
    fs.push(bad);
    assert!(matches!(
        unit(fs, PointerWidth::Bits64),
        Err(UnitError::Function {
            function: FunctionId(4),
            error: ValidationError::UnknownFunction(FunctionId(99))
        })
    ));
}
#[test]
fn every_callee_uses_the_units_explicit_pointer_profile() {
    let x = Value::UInt {
        ty: UInt::Usize,
        value: 1u64 << 40,
    };
    let wide = unit(fixtures::usize_call(), PointerWidth::Bits64).unwrap();
    assert_eq!(
        wide.execute(FunctionId(0), std::slice::from_ref(&x), 10),
        Ok(x.clone())
    );
    let narrow = unit(fixtures::usize_call(), PointerWidth::Bits32).unwrap();
    assert!(matches!(
        narrow.execute(FunctionId(0), std::slice::from_ref(&x), 10),
        Err(ExecutionError::ArgumentOutOfRange { index: 0 })
    ));
}
