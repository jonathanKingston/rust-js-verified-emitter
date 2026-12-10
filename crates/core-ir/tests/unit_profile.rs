use core_ir::*;

fn identity(profile: PointerWidth, ty: Type) -> ValidatedFunction {
    Function {
        parameters: vec![ty],
        result: ty,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), ty)],
            instructions: vec![],
            terminator: Terminator::Return(ValueId(0)),
        }],
    }
    .validate(profile)
    .unwrap()
}
fn exports() -> Vec<Export> {
    vec![Export {
        name: "run".into(),
        function: FunctionId(1),
    }]
}

#[test]
fn independently_validated_members_cannot_mix_pointer_profiles() {
    for (expected, actual) in [
        (PointerWidth::Bits32, PointerWidth::Bits64),
        (PointerWidth::Bits64, PointerWidth::Bits32),
    ] {
        for ty in [Type::UInt(UInt::Usize), Type::UInt(UInt::U32)] {
            let error = CompilationUnit::new(
                vec![identity(expected, ty), identity(actual, ty)],
                exports(),
                Boundary::CheckedRustScalars,
            )
            .unwrap_err();
            assert_eq!(
                error,
                UnitError::MixedPointerProfile {
                    function: FunctionId(1),
                    expected,
                    actual,
                }
            );
        }
    }
}

#[test]
fn one_profile_agrees_with_every_member_and_controls_usize_admission() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let ty = Type::UInt(UInt::Usize);
        let unit = CompilationUnit::new(
            vec![identity(profile, ty), identity(profile, ty)],
            exports(),
            Boundary::CheckedRustScalars,
        )
        .unwrap();
        assert_eq!(unit.profile(), profile);
        assert!(
            unit.functions()
                .iter()
                .all(|f| f.profile() == unit.profile())
        );
        let argument = Value::UInt {
            ty: UInt::Usize,
            value: u64::from(u32::MAX) + 1,
        };
        let result = unit.execute(FunctionId(1), std::slice::from_ref(&argument), 10);
        match profile {
            PointerWidth::Bits32 => {
                assert_eq!(result, Err(ExecutionError::ArgumentOutOfRange { index: 0 }))
            }
            PointerWidth::Bits64 => assert_eq!(result.unwrap(), argument),
        }
    }
}

#[test]
fn malformed_exports_keep_their_existing_error_precedence() {
    let mixed = || {
        vec![
            identity(PointerWidth::Bits32, Type::Bool),
            identity(PointerWidth::Bits64, Type::Bool),
        ]
    };
    assert_eq!(
        CompilationUnit::new(mixed(), vec![], Boundary::CheckedRustScalars).unwrap_err(),
        UnitError::NoExports,
    );
    assert_eq!(
        CompilationUnit::new(
            mixed(),
            vec![Export {
                name: "bad".into(),
                function: FunctionId(2)
            }],
            Boundary::CheckedRustScalars
        )
        .unwrap_err(),
        UnitError::UnknownFunction(FunctionId(2)),
    );
}
