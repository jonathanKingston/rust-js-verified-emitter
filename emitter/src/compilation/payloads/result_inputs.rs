//! The public receiver lives in an invocation-scoped boundary. Retain a
//! fully checked owned Core match, with every source projection marked.
use super::*;
use c::{ResultArm, result_inputs::Entry};

pub struct Inputs(pub(in crate::compilation) Vec<Entry>);

pub fn compile(input: &[u8], spec: &[u8]) -> Result<Option<Inputs>> {
    let manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, super::super::BoundarySpec::Scalars) {
        return Ok(None);
    }
    let (source, profile) = checked_llbc(input, &manifest)?;
    let Some(standard) = l::result_schema::identify(&source)? else {
        return Ok(None);
    };
    let t = &source.translated;
    if !t.fun_decls.iter().flatten().any(|d| {
        d.src == "Normal"
            && d.item_meta.is_local
            && d.item_meta
                .name
                .last()
                .and_then(l::PathPart::ident)
                .is_some_and(|n| manifest.roots.iter().any(|r| n == r))
            && d.signature["inputs"].as_array().is_some_and(|args| {
                args.iter()
                    .any(|arg| arg["Untagged"]["Adt"]["id"] == standard.def_id)
            })
    }) {
        return Ok(None);
    }
    if t.fun_decls.iter().flatten().any(|d| d.item_meta.is_extern) {
        return Err("Result receivers require an unhosted module".into());
    }
    let mut ctx = prepare(&source, &manifest, false)?;
    // Local to observed Results. Keep generic payload export and product
    // admission independent of this public receiver.
    ctx.signed_results = true;
    let mut functions = vec![];
    for i in 0..manifest.roots.len() {
        let Some(&Work::Source(id)) = ctx.queue.get(i) else {
            return Err("invalid Result root".into());
        };
        let d = ctx.function(id)?;
        let f = flow::lower_observed_result(&mut ctx, d)
            .map_err(|e| format!("Result input {id}: {e}"))?;
        if ctx.queue.len() != manifest.roots.len() || !ctx.records.is_empty() {
            return Err("Result inputs require closed scalar bodies".into());
        }
        functions.push(f);
    }
    let mut names = BTreeSet::new();
    let mut entries = vec![];
    for e in manifest.exports {
        let f = functions
            .get(e.function)
            .ok_or("export must refer to a selected root")?;
        backend_js::validate_export_name(&e.name).map_err(|e| e.to_string())?;
        if !backend_js::is_binding_name(&e.name) || !names.insert(e.name.clone()) {
            return Err("invalid Result input export".into());
        }
        let entry = Entry::new(e.name, f.clone(), profile)?;
        // This receiver is only used by the owned-collection policy.
        if entry.layout().payload(ResultArm::Err) == Type::Unit {
            return Err("owned scalar Result does not admit a unit error".into());
        }
        entries.push(entry);
    }
    if entries.is_empty() {
        return Err("missing Result input export".into());
    }
    Ok(Some(Inputs(entries)))
}

impl Inputs {
    pub fn emit(&self) -> Result<(String, String)> {
        let module =
            backend_js::payloads::result_inputs::lower(&self.0).map_err(|e| e.to_string())?;
        Ok((module.source().to_owned(), self.declarations()?))
    }

    pub(in crate::compilation) fn declarations(&self) -> Result<String> {
        fn text(ty: Type) -> Result<&'static str> {
            match ty {
                WORD | Type::I32 => Ok("number"),
                Type::Bool => Ok("boolean"),
                Type::Unit => Ok("undefined"),
                _ => Err("invalid scalar Result declaration".into()),
            }
        }
        let mut declarations = String::new();
        for entry in &self.0 {
            let name = &entry.core().exports()[0].name;
            let ok = text(entry.layout().payload(ResultArm::Ok))?;
            let err = text(entry.layout().payload(ResultArm::Err))?;
            let result = match entry.owned().ir().result {
                Type::Result(layout) => format!(
                    "{{ ok: {} }} | {{ err: {} }}",
                    text(layout.payload(ResultArm::Ok))?,
                    text(layout.payload(ResultArm::Err))?
                ),
                other => text(other)?.into(),
            };
            let mut args = format!("v: {{ ok: {ok} }} | {{ err: {err} }}");
            for (i, ty) in entry.core().functions()[0]
                .ir()
                .parameters
                .iter()
                .enumerate()
            {
                args.push_str(&format!(", p{i}: {}", text(*ty)?));
            }
            declarations.push_str(&format!("export function {name}({args}): {result};\n"));
        }
        Ok(declarations)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use c::result_inputs::Observation;
    use c::{ExecutionError, FunctionId, Host, HostCapability, HostFailure, Value};
    fn word(n: u64) -> Value {
        Value::UInt {
            ty: c::UInt::U32,
            value: n,
        }
    }

    struct Script {
        ok: bool,
        payload: Value,
        reads: Vec<String>,
        stop: Option<usize>,
    }
    impl Host for Script {
        fn call(
            &mut self,
            cap: &HostCapability,
            args: &[Value],
        ) -> std::result::Result<Value, HostFailure> {
            assert!(args.is_empty());
            self.reads.push(cap.name.clone());
            if self.stop == Some(self.reads.len()) {
                return Err(HostFailure {
                    message: "token".into(),
                });
            }
            Ok(match cap.name.as_str() {
                "live_result_is_ok" => Value::Bool(self.ok),
                "live_result_ok" if self.ok => self.payload.clone(),
                "live_result_err" if !self.ok => self.payload.clone(),
                _ => panic!("wrong-arm or unexpected host read"),
            })
        }
    }
    #[test]
    #[ignore = "requires extracted Result-returning matches"]
    fn private_return_slots() {
        let source = std::fs::read(std::env::var_os("LLBC_RETURNED_RESULTS").unwrap()).unwrap();
        let manifest = br#"{"roots":["flip"],"exports":[{"name":"flip","function":0}],"boundary":"checked_rust_scalars"}"#;
        let live = compile(&source, manifest).unwrap().unwrap();
        let entry = &live.0[0];
        let core = entry.core();
        let public = core.exports()[0].function;
        assert_eq!(public, FunctionId(2));
        let Type::Result(layout) = entry.owned().ir().result else {
            panic!()
        };
        let functions = core
            .functions()
            .iter()
            .map(|f| f.ir().clone())
            .collect::<Vec<_>>();
        let validate = |fs, root| {
            c::CompilationUnit::validate_with_hosts(
                fs,
                vec![c::Export {
                    name: "flip".into(),
                    function: root,
                }],
                c::Boundary::CheckedRustScalars,
                core.profile(),
                core.records().to_vec(),
                vec![],
                core.host_capabilities().to_vec(),
            )
        };
        assert!(matches!(
            validate(functions.clone(), FunctionId(0)),
            Err(c::UnitError::ResultExport(FunctionId(0)))
        ));
        let mut flipped = functions;
        let c::Operation::Record { fields, .. } =
            &mut flipped[1].blocks[1].instructions[2].operation
        else {
            panic!()
        };
        fields.swap(0, 1);
        assert!(validate(flipped, public).is_err());
        for (arm, other, v) in [
            (ResultArm::Ok, ResultArm::Err, word(0)),
            (ResultArm::Ok, ResultArm::Err, word(u32::MAX.into())),
            (ResultArm::Err, ResultArm::Ok, Value::Bool(false)),
            (ResultArm::Err, ResultArm::Ok, Value::Bool(true)),
        ] {
            let owned = Value::Result {
                layout: entry.layout(),
                arm,
                payload: v.clone().into(),
            };
            assert_eq!(
                entry.owned().execute(&[owned]),
                Ok(Value::Result {
                    layout,
                    arm: other,
                    payload: v.clone().into()
                })
            );
            let mut script = Script {
                ok: arm == ResultArm::Ok,
                payload: v.clone(),
                reads: vec![],
                stop: None,
            };
            let run = |host: &mut Script| {
                core.execute_with_host(public, &[], 128, &mut core.record_storage(), host)
            };
            let Value::Record(rec) = run(&mut script).unwrap() else {
                panic!()
            };
            assert_eq!(script.reads.len(), 2);
            assert_eq!(rec.fields().len(), 2);
            for (slot, field) in [ResultArm::Ok, ResultArm::Err]
                .into_iter()
                .zip(rec.fields())
            {
                let Value::Option { value, .. } = field else {
                    panic!()
                };
                assert_eq!(value.as_deref(), (slot == other).then_some(&v));
            }
            for i in 1..=2 {
                script.reads.clear();
                script.stop = Some(i);
                assert!(
                    matches!(run(&mut script),Err(ExecutionError::HostFailure{error,..}) if error.message=="token")
                );
                assert_eq!(script.reads.len(), i);
            }
        }
    }
    #[test]
    #[ignore = "requires signed Result extractions"]
    fn signed_arms() {
        let source = std::fs::read(std::env::var_os("LLBC_SIGNED_RESULTS").unwrap()).unwrap();
        for (name, yes, no, tail) in [
            (
                "signed",
                (Value::I32(-9), -9, true),
                (word(7), -1, false),
                false,
            ),
            (
                "negative",
                (Value::Bool(true), i32::MIN, false),
                (Value::I32(i32::MAX), i32::MAX, true),
                false,
            ),
            (
                "both",
                (Value::I32(i32::MIN), i32::MIN, true),
                (Value::I32(-1), -1, true),
                false,
            ),
            (
                "fallback",
                (Value::I32(-7), -7, true),
                (Value::Bool(false), -2, false),
                true,
            ),
        ] {
            let spec=serde_json::to_vec(&serde_json::json!({"roots":[name],"exports":[{"name":name,"function":0}],"boundary":"checked_rust_scalars"})).unwrap();
            assert!(super::super::compile(&source, &spec).is_err());
            let inputs = compile(&source, &spec).unwrap().unwrap();
            let entry = &inputs.0[0];
            let args = if tail { vec![Value::I32(-2)] } else { vec![] };
            let core = entry.core();
            for (arm, (v, answer, observed)) in [(ResultArm::Ok, yes), (ResultArm::Err, no)] {
                let mut owned = vec![Value::Result {
                    layout: entry.layout(),
                    arm,
                    payload: v.clone().into(),
                }];
                owned.extend_from_slice(&args);
                assert_eq!(entry.owned().execute(&owned), Ok(Value::I32(answer)));
                assert_eq!(entry.effects().contains(&Observation::Field(arm)), observed);
                for cut in 0..=1 + usize::from(observed) {
                    let mut host = Script {
                        ok: arm == ResultArm::Ok,
                        payload: v.clone(),
                        reads: vec![],
                        stop: (cut != 0).then_some(cut),
                    };
                    let result = core.execute_with_host(
                        FunctionId(0),
                        &args,
                        100,
                        &mut core.record_storage(),
                        &mut host,
                    );
                    if cut == 0 {
                        assert_eq!(result, Ok(Value::I32(answer)));
                        assert_eq!(host.reads.len(), 1 + usize::from(observed));
                    } else {
                        assert!(
                            matches!(result,Err(ExecutionError::HostFailure{error,..}) if error.message=="token")
                        );
                        assert_eq!(host.reads.len(), cut);
                    }
                }
            }
        }
    }
    #[test]
    #[ignore = "requires the scalar Result input fixture"]
    fn owned_and_live() {
        let source = std::fs::read(std::env::var_os("LLBC_RESULT_INPUTS").unwrap()).unwrap();
        let manifest=br#"{"roots":["selected","error_flag","either","accepted"],"exports":[{"name":"selected","function":0},{"name":"error_flag","function":1},{"name":"either","function":2},{"name":"accepted","function":3}],"boundary":"checked_rust_scalars"}"#;
        assert_eq!(
            super::super::compile(&source, manifest).err().unwrap(),
            "ResultExport(FunctionId(0))"
        );
        let inputs = compile(&source, manifest).unwrap().unwrap();
        assert_eq!(inputs.emit().unwrap(), inputs.emit().unwrap());
        let cases = [
            [
                (word(19), word(19), true),
                (Value::Bool(false), word(3), false),
            ],
            [
                (word(19), Value::Bool(false), false),
                (Value::Bool(true), Value::Bool(true), true),
            ],
            [(word(19), word(19), true), (word(7), word(7), true)],
            [
                (Value::Bool(false), Value::Bool(false), true),
                (word(19), Value::Bool(true), false),
            ],
        ];
        for (entry, arms) in inputs.0.iter().zip(cases) {
            let core = entry.core();
            let run = |script: &mut Script| {
                core.execute_with_host(FunctionId(0), &[], 100, &mut core.record_storage(), script)
            };
            for (arm, (input, output, observed)) in
                [ResultArm::Ok, ResultArm::Err].into_iter().zip(arms)
            {
                let owned = Value::Result {
                    layout: entry.layout(),
                    arm,
                    payload: input.clone().into(),
                };
                assert_eq!(entry.owned().execute(&[owned]), Ok(output.clone()));
                assert_eq!(entry.effects().contains(&Observation::Field(arm)), observed);
                let mut script = Script {
                    ok: arm == ResultArm::Ok,
                    payload: input,
                    reads: vec![],
                    stop: None,
                };
                assert_eq!(run(&mut script), Ok(output));
                assert_eq!(script.reads.len(), 1 + usize::from(observed));
                assert_eq!(script.reads[0], "live_result_is_ok");
                for i in 1..=script.reads.len() {
                    script.reads.clear();
                    script.stop = Some(i);
                    assert!(
                        matches!(run(&mut script),Err(ExecutionError::HostFailure{error,..}) if error.message=="token")
                    );
                    assert_eq!(script.reads.len(), i);
                }
                if observed {
                    script.stop = None;
                    script.payload = Value::Unit;
                    assert!(matches!(
                        run(&mut script),
                        Err(ExecutionError::HostResultShape(_))
                    ));
                }
            }
            let mut forged = entry.owned().ir().clone();
            let c::Terminator::MatchResult { ok, err, .. } = &mut forged.blocks[0].terminator
            else {
                panic!()
            };
            std::mem::swap(ok, err);
            assert!(Entry::new("changed".into(), forged, core.profile()).is_err());
        }
    }

    #[test]
    #[ignore = "requires the extracted unit and scalar Result fixtures"]
    fn unit_arms_and_scalar_edges() {
        let source = std::fs::read(std::env::var_os("LLBC_UNIT_RESULTS").unwrap()).unwrap();
        let manifest = |names: &[&str]| {
            let exports = names
                .iter()
                .enumerate()
                .map(|(i, n)| json!({"name":n,"function":i}))
                .collect::<Vec<_>>();
            serde_json::to_vec(
                &json!({"roots":names,"exports":exports,"boundary":"checked_rust_scalars"}),
            )
            .unwrap()
        };
        let roots = manifest(&["check", "recover", "flag", "select"]);
        let live = compile(&source, &roots).unwrap().unwrap();
        assert_eq!(live.emit().unwrap(), live.emit().unwrap());
        let cases = [
            (vec![], Value::Unit, word(8), word(1), word(8)),
            (
                vec![Value::Bool(false)],
                Value::Unit,
                Value::Bool(true),
                Value::Bool(false),
                Value::Bool(true),
            ),
            (
                vec![word(6)],
                word(7),
                Value::Bool(false),
                word(13),
                word(6),
            ),
            (
                vec![word(2), word(5)],
                Value::Unit,
                Value::Bool(true),
                word(2),
                word(5),
            ),
        ];
        for (entry, (args, yes, no, left, right)) in live.0.iter().zip(cases) {
            let core = entry.core();
            for (arm, payload, expected) in
                [(ResultArm::Ok, yes, left), (ResultArm::Err, no, right)]
            {
                let mut params = vec![Value::Result {
                    layout: entry.layout(),
                    arm,
                    payload: payload.clone().into(),
                }];
                params.extend(args.clone());
                assert_eq!(entry.owned().execute(&params), Ok(expected.clone()));
                let mut script = Script {
                    ok: arm == ResultArm::Ok,
                    payload,
                    reads: vec![],
                    stop: None,
                };
                assert_eq!(
                    core.execute_with_host(
                        FunctionId(0),
                        &args,
                        128,
                        &mut core.record_storage(),
                        &mut script
                    ),
                    Ok(expected)
                );
                if entry.layout().payload(arm) == Type::Unit {
                    assert_eq!(script.reads, ["live_result_is_ok"]);
                }
            }
        }
        // A permutation is well typed here, but not the original forwarding.
        for success in [true, false] {
            let mut swapped = live.0[3].owned().ir().clone();
            let c::Terminator::MatchResult { ok, err, .. } = &mut swapped.blocks[0].terminator
            else {
                panic!()
            };
            let edge = if success { ok } else { err };
            edge.arguments.swap(1, 2);
            let profile = live.0[3].core().profile();
            swapped.clone().validate(profile).unwrap();
            assert!(Entry::new("swapped".into(), swapped, profile).is_err());
        }
        let output =
            super::super::compile(&source, &manifest(&["make", "invert", "mark"])).unwrap();
        for b in [true, false] {
            let args = [json!(b)];
            for (name, expected) in [
                (
                    "make",
                    if b {
                        json!({"ok":null})
                    } else {
                        json!({"err":3})
                    },
                ),
                (
                    "invert",
                    if b {
                        json!({"err":null})
                    } else {
                        json!({"ok":false})
                    },
                ),
                (
                    "mark",
                    if b {
                        json!({"ok":null})
                    } else {
                        json!({"err":null})
                    },
                ),
            ] {
                assert_eq!(output.observe(name, &args).unwrap(), Some(expected));
            }
        }
    }
}
