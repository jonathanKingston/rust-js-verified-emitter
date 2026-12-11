use core_ir::*;
#[path = "support/hosts.rs"]
mod fixtures;

fn u32v(value: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: value.into(),
    }
}

/// A tiny DOM: handle -> first child, plus a log of host calls in order.
struct Dom {
    first_child: u32,
    log: Vec<(HostId, Vec<Value>)>,
    lie: Option<Value>,
    throw: bool,
}
impl Host for Dom {
    fn call(
        &mut self,
        capability: &HostCapability,
        arguments: &[Value],
    ) -> Result<Value, HostFailure> {
        let import = HostId(
            fixtures::imports()
                .iter()
                .position(|entry| entry.capability() == *capability)
                .unwrap(),
        );
        self.log.push((import, arguments.to_vec()));
        if self.throw && import == fixtures::APPEND {
            return Err(HostFailure {
                message: "HierarchyRequestError".into(),
            });
        }
        if let Some(value) = self.lie.clone() {
            return Ok(value);
        }
        Ok(match import {
            fixtures::FIRST_CHILD => u32v(self.first_child),
            fixtures::APPEND => Value::Unit,
            _ => Value::Bool(true),
        })
    }
}
fn dom(first_child: u32) -> Dom {
    Dom {
        first_child,
        log: vec![],
        lie: None,
        throw: false,
    }
}

#[test]
fn host_calls_run_in_program_order_with_checked_results() {
    let unit = fixtures::unit(PointerWidth::Bits64).unwrap();
    assert_eq!(
        unit.host_capabilities(),
        fixtures::imports()
            .iter()
            .map(HostImport::capability)
            .collect::<Vec<_>>()
    );
    let mut host = dom(7);
    assert_eq!(
        unit.execute_with_host(FunctionId(0), &[u32v(1), u32v(2)], 100, &mut host),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        host.log,
        vec![
            (fixtures::FIRST_CHILD, vec![u32v(1)]),
            (fixtures::APPEND, vec![u32v(2), u32v(7)]),
            (fixtures::IS_CONNECTED, vec![u32v(7)]),
        ]
    );
    // A zero handle panics before any later host effect.
    let mut host = dom(0);
    assert_eq!(
        unit.execute_with_host(FunctionId(0), &[u32v(1), u32v(2)], 100, &mut host),
        Err(ExecutionError::Trap(Trap::Explicit))
    );
    assert_eq!(host.log.len(), 1);
}

#[test]
fn host_exceptions_and_ill_typed_results_stop_execution() {
    let unit = fixtures::unit(PointerWidth::Bits32).unwrap();
    let mut host = dom(7);
    host.throw = true;
    assert_eq!(
        unit.execute_with_host(FunctionId(0), &[u32v(1), u32v(2)], 100, &mut host),
        Err(ExecutionError::HostFailure {
            capability: fixtures::APPEND,
            error: HostFailure {
                message: "HierarchyRequestError".into()
            },
        })
    );
    assert_eq!(host.log.len(), 2, "no call after the throwing one");
    for lie in [
        Value::Bool(true),
        Value::Unit,
        Value::UInt {
            ty: UInt::U8,
            value: 1,
        },
        Value::UInt {
            ty: UInt::U32,
            value: 1 << 32,
        },
    ] {
        let mut host = dom(7);
        host.lie = Some(lie.clone());
        assert_eq!(
            unit.execute_with_host(FunctionId(0), &[u32v(1), u32v(2)], 100, &mut host),
            Err(if matches!(lie, Value::UInt { ty: UInt::U32, .. }) {
                ExecutionError::HostResultOutOfRange(fixtures::FIRST_CHILD)
            } else {
                ExecutionError::HostResultShape(fixtures::FIRST_CHILD)
            })
        );
    }
    // Without a host context, the first host call refuses.
    assert_eq!(
        unit.execute(FunctionId(0), &[u32v(1), u32v(2)], 100),
        Err(ExecutionError::HostContextRequired(fixtures::FIRST_CHILD))
    );
}

#[test]
fn host_signatures_arity_and_types_are_validated() {
    let validate = |function: Function, hosts: Vec<HostImport>| {
        CompilationUnit::validate_with_scalar_host_imports(
            vec![function],
            vec![Export {
                name: "run".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            PointerWidth::Bits64,
            vec![],
            &hosts,
        )
    };
    // Standalone validation has no host table.
    assert_eq!(
        fixtures::move_first()
            .validate(PointerWidth::Bits64)
            .unwrap_err(),
        ValidationError::UnknownHostCapability(fixtures::FIRST_CHILD)
    );
    let mut wrong_arity = fixtures::imports();
    wrong_arity[0].parameters.push(Type::Bool);
    assert!(matches!(
        validate(fixtures::move_first(), wrong_arity),
        Err(UnitError::Function {
            error: ValidationError::HostArity {
                capability: fixtures::FIRST_CHILD,
                expected: 2,
                actual: 1,
            },
            ..
        })
    ));
    let mut wrong_type = fixtures::imports();
    wrong_type[2].result = Type::UInt(UInt::U32);
    assert!(matches!(
        validate(fixtures::move_first(), wrong_type),
        Err(UnitError::Function {
            error: ValidationError::TypeMismatch { .. },
            ..
        })
    ));
    for unsupported in [
        Type::UInt(UInt::U8),
        Type::UInt(UInt::Usize),
        Type::ByteSlice,
    ] {
        let mut hosts = fixtures::imports();
        hosts[0].result = unsupported;
        assert!(matches!(
            validate(fixtures::move_first(), hosts),
            Err(UnitError::InvalidHostImport(fixtures::FIRST_CHILD))
        ));
    }
    let mut unit_argument = fixtures::imports();
    unit_argument[0].parameters[0] = Type::Unit;
    assert!(matches!(
        validate(fixtures::move_first(), unit_argument),
        Err(UnitError::InvalidHostImport(fixtures::FIRST_CHILD))
    ));
    let mut duplicate = fixtures::imports();
    duplicate.push(duplicate[0].clone());
    assert_eq!(
        validate(fixtures::move_first(), duplicate).unwrap_err(),
        UnitError::InvalidHostImport(HostId(3))
    );
    let mut empty = fixtures::imports();
    empty[1].module.clear();
    assert_eq!(
        validate(fixtures::move_first(), empty).unwrap_err(),
        UnitError::InvalidHostImport(HostId(1))
    );
}

#[test]
fn contracts_outside_the_scalar_host_abi_name_their_dependency() {
    let module = fixtures::MODULE;
    assert_eq!(
        HostImport::from_contract(module, "dom_text", &["u32", "text"], "unit"),
        Err(ContractError::NeedsText("text".into()))
    );
    assert_eq!(
        HostImport::from_contract(module, "dom_get_attribute", &["u32"], "?text"),
        Err(ContractError::NeedsOption("?text".into()))
    );
    assert_eq!(
        HostImport::from_contract(module, "dom_query", &["u32"], "result(u32,{name:text})"),
        Err(ContractError::NeedsResult("result(u32,{name:text})".into()))
    );
    assert_eq!(
        HostImport::from_contract(module, "dom_x", &["unit"], "unit"),
        Err(ContractError::Unsupported("unit".into()))
    );
    assert_eq!(
        HostImport::from_contract(module, "dom_scroll_top", &["u32"], "i32"),
        Err(ContractError::NeedsNumber("i32".into()))
    );
    assert_eq!(
        HostImport::from_contract(module, "dom_x", &["u64"], "unit"),
        Err(ContractError::Unsupported("u64".into()))
    );
}
