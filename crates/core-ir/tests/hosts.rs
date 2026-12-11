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
    log: Vec<(String, Vec<Value>)>,
    lie: Option<Value>,
    throw: bool,
}
impl Host for Dom {
    fn call(
        &mut self,
        capability: &HostCapability,
        arguments: &[Value],
    ) -> Result<Value, HostFailure> {
        self.log.push((capability.name.clone(), arguments.to_vec()));
        if self.throw && capability.name == "dom_append" {
            return Err(HostFailure {
                message: "HierarchyRequestError".into(),
            });
        }
        if let Some(value) = self.lie.clone() {
            return Ok(value);
        }
        Ok(match capability.name.as_str() {
            "dom_first_child" => u32v(self.first_child),
            "dom_append" => Value::Unit,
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
fn run(unit: &CompilationUnit, host: &mut Dom) -> Result<Value, ExecutionError> {
    let mut storage = unit.record_storage();
    unit.execute_with_host(FunctionId(0), &[u32v(1), u32v(2)], 100, &mut storage, host)
}

#[test]
fn host_calls_run_in_program_order_with_checked_results() {
    let unit = fixtures::unit(PointerWidth::Bits64).unwrap();
    let mut host = dom(7);
    assert_eq!(run(&unit, &mut host), Ok(Value::Bool(true)));
    assert_eq!(
        host.log,
        vec![
            ("dom_first_child".into(), vec![u32v(1)]),
            ("dom_append".into(), vec![u32v(2), u32v(7)]),
            ("dom_is_connected".into(), vec![u32v(7)]),
        ]
    );
    // A zero handle panics before any later host effect.
    let mut host = dom(0);
    assert_eq!(
        run(&unit, &mut host),
        Err(ExecutionError::Trap(Trap::Explicit))
    );
    assert_eq!(host.log.len(), 1);
}

#[test]
fn host_failures_and_ill_typed_results_stop_execution() {
    let unit = fixtures::unit(PointerWidth::Bits32).unwrap();
    let mut host = dom(7);
    host.throw = true;
    assert_eq!(
        run(&unit, &mut host),
        Err(ExecutionError::HostFailure {
            capability: fixtures::APPEND,
            error: HostFailure {
                message: "HierarchyRequestError".into(),
            },
        })
    );
    assert_eq!(host.log.len(), 2, "no call after the failing one");
    for lie in [
        Value::Bool(true),
        Value::Unit,
        Value::UInt {
            ty: UInt::U8,
            value: 1,
        },
    ] {
        let mut host = dom(7);
        host.lie = Some(lie);
        assert_eq!(
            run(&unit, &mut host),
            Err(ExecutionError::HostResultShape(fixtures::FIRST_CHILD))
        );
        assert_eq!(host.log.len(), 1);
    }
    let mut host = dom(7);
    host.lie = Some(Value::UInt {
        ty: UInt::U32,
        value: 1 << 32,
    });
    assert_eq!(
        run(&unit, &mut host),
        Err(ExecutionError::HostResultOutOfRange(fixtures::FIRST_CHILD))
    );
    // Without a host context, the first host call refuses.
    assert_eq!(
        unit.execute(FunctionId(0), &[u32v(1), u32v(2)], 100),
        Err(ExecutionError::HostContextRequired(fixtures::FIRST_CHILD))
    );
}

#[test]
fn host_signatures_arity_and_types_are_validated() {
    let validate = |capabilities: Vec<HostCapability>| {
        CompilationUnit::validate_with_hosts(
            vec![fixtures::move_first()],
            vec![Export {
                name: "run".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            PointerWidth::Bits64,
            vec![],
            vec![],
            capabilities,
        )
    };
    // Standalone validation has no capability table.
    assert_eq!(
        fixtures::move_first()
            .validate(PointerWidth::Bits64)
            .unwrap_err(),
        ValidationError::UnknownHostCapability(fixtures::FIRST_CHILD)
    );
    let mut wrong_arity = fixtures::capabilities();
    wrong_arity[0].parameters.push(Type::Bool);
    assert!(matches!(
        validate(wrong_arity),
        Err(UnitError::Function {
            error: ValidationError::HostArity {
                capability: fixtures::FIRST_CHILD,
                expected: 2,
                actual: 1,
            },
            ..
        })
    ));
    let mut wrong_type = fixtures::capabilities();
    wrong_type[2].result = Type::UInt(UInt::U32);
    assert!(matches!(
        validate(wrong_type),
        Err(UnitError::Function {
            error: ValidationError::TypeMismatch { .. },
            ..
        })
    ));
    let mut borrowed = fixtures::capabilities();
    borrowed[0].result = Type::ByteSlice;
    assert_eq!(
        validate(borrowed).unwrap_err(),
        UnitError::Host(HostCapabilityError::BorrowedStorage {
            capability: fixtures::FIRST_CHILD,
            ty: Type::ByteSlice,
        })
    );
    let mut duplicate = fixtures::capabilities();
    duplicate.push(duplicate[0].clone());
    assert_eq!(
        validate(duplicate).unwrap_err(),
        UnitError::Host(HostCapabilityError::DuplicateName("dom_first_child".into()))
    );
    let mut empty = fixtures::capabilities();
    empty[1].name.clear();
    assert_eq!(
        validate(empty).unwrap_err(),
        UnitError::Host(HostCapabilityError::EmptyName(fixtures::APPEND))
    );
}

#[test]
fn contracts_outside_the_scalar_host_abi_name_their_dependency() {
    let admitted = HostCapability::from_contract("dom_append", &["u32", "u32"], "unit").unwrap();
    assert_eq!(admitted, fixtures::capabilities()[1]);
    assert_eq!(
        HostCapability::from_contract("dom_text", &["u32", "text"], "unit"),
        Err(ContractError::NeedsText("text".into()))
    );
    assert_eq!(
        HostCapability::from_contract("dom_get_attribute", &["u32"], "?text"),
        Err(ContractError::NeedsOption("?text".into()))
    );
    assert_eq!(
        HostCapability::from_contract("dom_query", &["u32"], "result(u32,{name:text})"),
        Err(ContractError::NeedsResult("result(u32,{name:text})".into()))
    );
    assert_eq!(
        HostCapability::from_contract("dom_x", &["unit"], "unit"),
        Err(ContractError::Unsupported("unit".into()))
    );
    assert_eq!(
        HostCapability::from_contract("dom_scroll_top", &["u32"], "i32"),
        Err(ContractError::NeedsNumber("i32".into()))
    );
    assert_eq!(
        HostCapability::from_contract("dom_x", &["u64"], "unit"),
        Err(ContractError::Unsupported("u64".into()))
    );
}
