//! Two checked record positions can be backed by one live JS identity.
use c::{ExternalEffect as E, Value as V};
use core_ir as c;

struct Calls<'a> {
    kinds: &'a [c::HostCapability],
    roles: &'a c::ExternalAbi,
    history: Vec<(u64, usize, Option<V>)>,
    cut: usize,
}
impl c::Host for Calls<'_> {
    fn call(&mut self, cap: &c::HostCapability, values: &[V]) -> Result<V, c::HostFailure> {
        let id = c::HostCapabilityId(self.kinds.iter().position(|x| x == cap).unwrap());
        let V::External(handle) = &values[0] else {
            panic!()
        };
        let (field, result) = match self.roles.effect(id).unwrap() {
            E::LoadTransferSource { field, .. } => (field, word(23)),
            E::WriteDataField { field, .. } => (field, V::Unit),
            _ => panic!("unrelated authority"),
        };
        self.history
            .push((handle.token(), field, values.get(1).cloned()));
        if self.cut == self.history.len() {
            return Err(c::HostFailure {
                message: "sentinel".into(),
            });
        }
        Ok(result)
    }
}
fn word(n: u32) -> V {
    V::UInt {
        ty: c::UInt::U32,
        value: n.into(),
    }
}

#[test]
#[ignore = "requires fresh paired receiver extraction"]
fn checked_transfer() {
    let data = std::fs::read(std::env::var_os("LLBC_PAIRED_FIELDS").unwrap()).unwrap();
    for (name, field, reset) in [("copy", 0, 0), ("take", 1, 17)] {
        let spec=serde_json::to_vec(&serde_json::json!({"roots":[name],"exports":[{"name":name,"function":0}],"boundary":"checked_rust_scalars"})).unwrap();
        let (unit, _) = crate::compilation::compile_standalone_external(&data, &spec).unwrap();
        let root = c::FunctionId(0);
        let c::Type::External(ty) = unit.signature(root).unwrap().0[0] else {
            panic!()
        };
        let abi = unit.external_abi().unwrap();
        let functions = || {
            unit.functions()
                .iter()
                .map(|f| f.ir().clone())
                .collect::<Vec<_>>()
        };
        let validate = |f, layout| {
            c::CompilationUnit::validate_with_external_hosts(
                f,
                unit.exports().to_vec(),
                unit.profile(),
                unit.records().to_vec(),
                unit.enums().to_vec(),
                unit.host_capabilities().to_vec(),
                layout,
            )
        };
        assert!(validate(functions(), abi.clone()).is_ok());

        for index in [0, 1, 3] {
            let mut forged = functions();
            let block = &mut forged[0].blocks[0];
            let c::Operation::HostCall { arguments, .. } = &mut block.instructions[index].operation
            else {
                panic!()
            };
            arguments[0] = block.parameters[usize::from(index == 1)].0;
            assert!(matches!(
                validate(forged, abi.clone()),
                Err(c::UnitError::External(_))
            ));
        }
        let mut forged = functions();
        let block = &mut forged[0].blocks[0];
        let stale = block.instructions[0].result;
        let c::Operation::HostCall { arguments, .. } = &mut block.instructions[3].operation else {
            panic!()
        };
        arguments[1] = stale;
        assert!(matches!(
            validate(forged, abi.clone()),
            Err(c::UnitError::External(_))
        ));
        let mut forged = abi.clone();
        let mut seen = false;
        for entry in &mut forged.capabilities {
            if let E::LoadTransferSource { record, field } = entry.effect {
                entry.effect = E::LoadCopySource { record, field };
                seen = true;
            }
        }
        assert!(
            seen && matches!(
                validate(functions(), forged),
                Err(c::UnitError::External(_))
            )
        );
        for source in [10, 20] {
            let trace = [
                (source, field, None),
                (10, 0, Some(word(23))),
                (source, field, Some(word(reset))),
            ];
            for cut in 0..=3 {
                let mut host = Calls {
                    kinds: unit.host_capabilities(),
                    roles: abi,
                    history: vec![],
                    cut,
                };
                let rec = |i| V::External(c::ExternalHandle::new(ty, i));
                let result = unit.execute_with_host(
                    root,
                    &[rec(10), rec(source)],
                    200,
                    &mut unit.record_storage(),
                    &mut host,
                );
                if cut == 0 {
                    assert_eq!(result, Ok(V::Unit));
                    assert_eq!(host.history, trace);
                } else {
                    assert!(
                        matches!(result,Err(c::ExecutionError::HostFailure{error,..}) if error.message=="sentinel")
                    );
                    assert_eq!(host.history, &trace[..cut]);
                }
            }
        }
    }
}
