//! The public receiver lives in an invocation-scoped boundary. Retain a
//! fully checked owned Core match, with every source projection marked.
use super::*;
use c::{ResultArm, result_inputs::Entry};

pub struct Inputs(Vec<Entry>);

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
        entries.push(Entry::new(e.name, f.clone(), profile)?);
    }
    if entries.is_empty() {
        return Err("missing Result input export".into());
    }
    Ok(Some(Inputs(entries)))
}

impl Inputs {
    pub fn emit(&self) -> Result<(String, String)> {
        fn text(ty: Type) -> Result<&'static str> {
            match ty {
                WORD => Ok("number"),
                Type::Bool => Ok("boolean"),
                _ => Err("invalid scalar Result declaration".into()),
            }
        }
        let module =
            backend_js::payloads::result_inputs::lower(&self.0).map_err(|e| e.to_string())?;
        let mut declarations = String::new();
        for entry in &self.0 {
            let name = &entry.core().exports()[0].name;
            let ok = text(entry.layout().payload(ResultArm::Ok))?;
            let err = text(entry.layout().payload(ResultArm::Err))?;
            let result = text(entry.owned().ir().result)?;
            declarations.push_str(&format!(
                "export function {name}(v: {{ ok: {ok} }} | {{ err: {err} }}): {result};\n"
            ));
        }
        Ok((module.source().to_owned(), declarations))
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
}
