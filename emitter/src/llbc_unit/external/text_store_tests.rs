use core_ir::{self as c, ExternalEffect as E, Value as V};
#[derive(Default)]
struct Host {
    fail: bool,
    writes: Vec<Vec<V>>,
}
impl c::Host for Host {
    fn call(&mut self, _: &c::HostCapability, args: &[V]) -> Result<V, c::HostFailure> {
        self.writes.push(args.to_vec());
        if self.fail {
            Err(c::HostFailure {
                message: "setter".into(),
            })
        } else {
            Ok(V::Unit)
        }
    }
}
#[test]
#[ignore = "requires fresh text replacement extraction"]
fn replace_checked_text() {
    let data = std::fs::read(std::env::var_os("LLBC_TEXT_REPLACEMENT").unwrap()).unwrap();
    for (name, index) in [("set", 0), ("update", 1)] {
        let spec=serde_json::to_vec(&serde_json::json!({"roots":[name],"exports":[{"name":name,"function":0}],"boundary":"checked_rust_scalars"})).unwrap();
        let (unit, _) = crate::compilation::compile_standalone_external(&data, &spec).unwrap();
        let root = c::FunctionId(0);
        let c::Type::External(ty) = unit.signature(root).unwrap().0[0] else {
            panic!()
        };
        let receiver = V::External(c::ExternalHandle::new(ty, 79));
        let abi = unit.external_abi().unwrap();
        assert_eq!(abi.capabilities.len(), 1);
        assert!(matches!(abi.capabilities[0].effect,E::WriteDataField{field,..} if field==index));
        for text in ["", "é", "👋", "a\0b"] {
            for fail in [false, true] {
                let mut host = Host {
                    fail,
                    ..Host::default()
                };
                let args = [receiver.clone(), V::Str(text.into())];
                let result =
                    unit.execute_with_host(root, &args, 200, &mut unit.record_storage(), &mut host);
                if fail {
                    assert!(
                        matches!(result,Err(c::ExecutionError::HostFailure{error,..})if error.message=="setter")
                    );
                } else {
                    assert_eq!(result, Ok(V::Unit));
                }
                assert_eq!(
                    host.writes,
                    [vec![receiver.clone(), V::String(text.into())]]
                );
            }
        }
        let mut functions = unit
            .functions()
            .iter()
            .map(|f| f.ir().clone())
            .collect::<Vec<_>>();
        let block = &mut functions[0].blocks[0];
        let mut extra = block.instructions[1].clone();
        extra.result = c::ValueId(4);
        block.instructions.push(extra);
        block.terminator = c::Terminator::Return(c::ValueId(4));
        assert!(matches!(
            c::CompilationUnit::validate_with_external_hosts(
                functions,
                unit.exports().to_vec(),
                unit.profile(),
                unit.records().to_vec(),
                unit.enums().to_vec(),
                unit.host_capabilities().to_vec(),
                abi.clone()
            ),
            Err(c::UnitError::External(_))
        ));
    }
}
