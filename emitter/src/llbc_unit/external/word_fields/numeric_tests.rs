//! Replay the exact external effect order from the two selected Rust roots.
use c::{ExternalEffect as E, Value as V};
use core_ir as c;

struct Calls<'a> {
    kinds: &'a [c::HostCapability],
    roles: &'a c::ExternalAbi,
    read: usize,
    stored: Vec<V>,
    fail_at: Option<usize>,
    seen: usize,
}
impl c::Host for Calls<'_> {
    fn call(&mut self, cap: &c::HostCapability, values: &[V]) -> Result<V, c::HostFailure> {
        let id = c::HostCapabilityId(self.kinds.iter().position(|h| h == cap).unwrap());
        let V::External(handle) = &values[0] else {
            panic!()
        };
        assert_eq!(handle.token(), 77);
        self.seen += 1;
        if self.fail_at == Some(self.seen) {
            return Err(c::HostFailure {
                message: "sentinel".into(),
            });
        }
        match self.roles.effect(id).unwrap() {
            E::LoadNumeric { field: 0, .. } => {
                self.read += 1;
                assert_eq!(values.len(), 1);
                Ok(if cap.result == c::Type::F64 {
                    V::F64(if self.read == 1 { 3.25_f64 } else { -0.0_f64 }.to_bits())
                } else {
                    V::I32(-17)
                })
            }
            E::StoreNumeric { field: 0, .. } => {
                assert_eq!(values.len(), 2);
                self.stored.push(values[1].clone());
                Ok(V::Unit)
            }
            _ => panic!("unrelated authority"),
        }
    }
}
#[test]
#[ignore = "requires fresh numeric field extraction"]
fn checked_live_writes() {
    let data = std::fs::read(std::env::var_os("LLBC_NUMERIC_FIELDS").unwrap()).unwrap();
    for (name, arg, expected, written, n) in [
        (
            "move_x",
            V::F64(1.25_f64.to_bits()),
            V::F64((-0.0_f64).to_bits()),
            V::F64(4.5_f64.to_bits()),
            3usize,
        ),
        (
            "store_read",
            V::I32(i32::MIN),
            V::I32(-17),
            V::I32(i32::MIN),
            2,
        ),
        ("set", V::I32(i32::MAX), V::Unit, V::I32(i32::MAX), 1),
        (
            "replace",
            V::F64(f64::INFINITY.to_bits()),
            V::Unit,
            V::F64(f64::INFINITY.to_bits()),
            1,
        ),
    ] {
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
        let pos = abi
            .capabilities
            .iter()
            .position(|p| matches!(p.effect, E::StoreNumeric { .. }))
            .unwrap();
        let E::StoreNumeric { record, field } = abi.capabilities[pos].effect else {
            panic!()
        };
        for effect in [
            E::LoadNumeric { record, field },
            E::StoreNumeric { record, field: 99 },
            E::WriteDataField { record, field },
        ] {
            let mut changed = abi.clone();
            changed.capabilities[pos].effect = effect;
            assert!(matches!(
                validate(functions(), changed),
                Err(c::UnitError::External(_))
            ));
        }
        if name == "move_x" {
            let mut forged = functions();
            let block = &mut forged[0].blocks[0];
            block.terminator = c::Terminator::Return(block.instructions[0].result);
            assert!(matches!(
                validate(forged, abi.clone()),
                Err(c::UnitError::External(_))
            ));
            let mut forged = functions();
            let ops = &mut forged[0].blocks[0].instructions;
            ops.last_mut().unwrap().operation = ops[0].operation.clone();
            assert!(matches!(
                validate(forged, abi.clone()),
                Err(c::UnitError::External(_))
            ));
        }
        for cut in 0..=n {
            let mut host = Calls {
                kinds: unit.host_capabilities(),
                roles: abi,
                read: 0,
                stored: vec![],
                fail_at: (cut > 0).then_some(cut),
                seen: 0,
            };
            let input = V::External(c::ExternalHandle::new(ty, 77));
            let res = unit.execute_with_host(
                root,
                &[input, arg.clone()],
                200,
                &mut unit.record_storage(),
                &mut host,
            );
            let store = if name == "move_x" { 2 } else { 1 };
            if cut == 0 {
                assert_eq!(res, Ok(expected.clone()));
                assert_eq!(host.seen, n);
            } else {
                assert!(
                    matches!(res,Err(c::ExecutionError::HostFailure{error,..}) if error.message=="sentinel")
                );
                assert_eq!(host.seen, cut);
            }
            if cut == 0 || cut > store {
                assert_eq!(host.stored.as_slice(), std::slice::from_ref(&written));
            } else {
                assert!(host.stored.is_empty());
            }
        }
    }
}
