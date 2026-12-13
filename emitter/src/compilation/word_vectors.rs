//! Explicit public root selection. All selected inputs must have a closed
//! word vector schedule. No imports or ambient host mappings participate.
use super::{BoundarySpec, checked_llbc, checked_manifest};
use crate::{
    llbc as l,
    scalar_core::{dispatch_prefix::nominals, vectors::Intrinsics},
};
use core_ir::word_vectors::{Action, Entry};
use std::collections::BTreeSet;

const ROOT: &str = "expected an unhosted word vector root";
pub struct Unit(Vec<Entry>);

pub fn compile(input: &[u8], spec: &[u8]) -> Result<Option<Unit>, String> {
    let manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars) {
        return Ok(None);
    }
    let (source, profile) = checked_llbc(input, &manifest)?;
    let t = &source.translated;
    let types = Intrinsics::type_metadata(&source)?;
    let matches = |d: &l::Declaration, name: &str| {
        d.src == "Normal"
            && d.item_meta.is_local
            && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
    };
    if !t
        .fun_decls
        .iter()
        .flatten()
        .any(|d| types.word_receiver(d) && manifest.roots.iter().any(|r| matches(d, r)))
    {
        return Ok(None);
    }
    if t.fun_decls.iter().enumerate().any(|(i, d)| {
        d.as_ref()
            .is_some_and(|d| d.item_meta.is_extern || d.def_id != i)
    }) || t
        .type_decls
        .iter()
        .enumerate()
        .any(|(i, d)| d.as_ref().is_some_and(|d| d.def_id != i))
        || t.trait_decls
            .iter()
            .enumerate()
            .any(|(i, d)| d.as_ref().is_some_and(|d| d.def_id != i))
        || t.trait_impls.as_ref().is_none_or(|v| {
            v.iter()
                .enumerate()
                .any(|(i, d)| !d.is_null() && d["def_id"] != i)
        })
    {
        return Err(ROOT.into());
    }
    let intrinsics = Intrinsics::identify(&source)?;
    let mut actions = vec![];
    for name in &manifest.roots {
        let mut candidates = t.fun_decls.iter().flatten().filter(|d| matches(d, name));
        let d = candidates.next().ok_or(ROOT)?;
        if candidates.next().is_some()
            || !nominals::closed_local(d)
            || !d.item_meta.attr_info.public
            || d.body.as_object().is_none_or(|m| m.len() != 1)
            || !matches!(d.item_meta.name.as_slice(),[l::PathPart::Ident{ident:(krate,a)},l::PathPart::Ident{ident:(_,b)}] if krate==&t.crate_name && a==0 && b==0)
        {
            return Err(ROOT.into());
        }
        actions.push(intrinsics.word_action(&source, d)?);
    }
    let mut entries = vec![];
    let mut seen = BTreeSet::new();
    for e in manifest.exports {
        backend_js::validate_export_name(&e.name).map_err(|e| e.to_string())?;
        if !backend_js::is_binding_name(&e.name) || !seen.insert(e.name.clone()) {
            return Err(ROOT.into());
        }
        entries.push(
            Entry::new(e.name, *actions.get(e.function).ok_or(ROOT)?, profile)
                .map_err(|e| e.to_string())?,
        );
    }
    if entries.is_empty() {
        return Err(ROOT.into());
    }
    Ok(Some(Unit(entries)))
}

impl Unit {
    pub fn emit(&self) -> Result<(String, String), String> {
        let js = backend_js::word_vectors::lower(&self.0).map_err(|e| e.to_string())?;
        let mut ts = String::new();
        for entry in &self.0 {
            let name = &entry.core().exports()[0].name;
            let sig = match entry.action() {
                Action::Read(_) => "(v: Array<number>): number",
                Action::ReadArgument => "(v: Array<number>, i: number): number",
                Action::PushOwned => "(v: Array<number>, x: number): Array<number>",
                Action::PushBorrowed => "(v: Array<number>, x: number): void",
            };
            ts.push_str(&format!("export function {name}{sig};\n"));
        }
        Ok((js.source().into(), ts))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_ir::{
        ExecutionError, FunctionId, Host, HostCapability, HostFailure, Trap, UInt, Value,
    };
    fn size(value: u64) -> Value {
        Value::UInt {
            ty: UInt::Usize,
            value,
        }
    }
    fn word(value: u64) -> Value {
        Value::UInt {
            ty: UInt::U32,
            value,
        }
    }
    struct Live {
        length: u64,
        fail: bool,
        wrong: bool,
        trace: Vec<&'static str>,
        stored: Vec<Value>,
    }
    impl Host for Live {
        fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
            let out = match cap.name.as_str() {
                "word_vec_length" => {
                    self.trace.push("len");
                    assert!(args.is_empty());
                    size(self.length)
                }
                "word_vec_element" => {
                    self.trace.push("read");
                    let index = if self.length == 1 << 32 {
                        u64::from(u32::MAX)
                    } else {
                        2
                    };
                    assert_eq!(args, [size(index)]);
                    word(19)
                }
                "word_vec_push" => {
                    self.trace.push("push");
                    assert_eq!(args, [word(17)]);
                    self.stored.extend_from_slice(args);
                    Value::Unit
                }
                _ => panic!("unauthorized operation"),
            };
            if self.fail && cap.name != "word_vec_length" {
                return Err(HostFailure {
                    message: "token".into(),
                });
            }
            Ok(if self.wrong && cap.name == "word_vec_element" {
                Value::Bool(true)
            } else {
                out
            })
        }
    }
    #[test]
    #[ignore = "requires pinned word vector LLBC"]
    fn live_vector_operations() {
        let input = std::fs::read(std::env::var_os("LLBC_WORD_VECTORS").unwrap()).unwrap();
        let manifest=br#"{"roots":["third","append","extend"],"exports":[{"name":"third","function":0},{"name":"append","function":1},{"name":"extend","function":2}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile(&input, manifest).unwrap().unwrap();
        assert_eq!(unit.emit().unwrap(), unit.emit().unwrap());
        assert_eq!(
            unit.0.iter().map(Entry::action).collect::<Vec<_>>(),
            [Action::Read(2), Action::PushOwned, Action::PushBorrowed]
        );
        let run = |i: usize, args: &[Value], live: &mut Live| {
            let u = unit.0[i].core();
            u.execute_with_host(FunctionId(0), args, 128, &mut u.record_storage(), live)
        };
        let mut live = Live {
            length: 2,
            fail: false,
            wrong: false,
            trace: vec![],
            stored: vec![],
        };
        assert_eq!(
            run(0, &[], &mut live),
            Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
        );
        assert_eq!(live.trace, ["len"]);
        live.length = 3;
        assert_eq!(run(0, &[], &mut live), Ok(word(19)));
        assert_eq!(live.trace, ["len", "len", "read"]);
        live.wrong = true;
        assert!(matches!(
            run(0, &[], &mut live),
            Err(ExecutionError::HostResultShape(_))
        ));
        live.fail = true;
        assert!(
            matches!(run(0,&[],&mut live),Err(ExecutionError::HostFailure{error,..}) if error.message=="token")
        );
        for i in 1..=2 {
            live.trace.clear();
            live.stored.clear();
            live.fail = false;
            assert_eq!(run(i, &[word(17)], &mut live), Ok(Value::Unit));
            live.fail = true;
            assert!(
                matches!(run(i,&[word(17)],&mut live),Err(ExecutionError::HostFailure{error,..}) if error.message=="token")
            );
            assert_eq!(live.trace, ["push", "push"]);
            assert_eq!(live.stored, [word(17), word(17)]);
        }
    }
    #[test]
    #[ignore = "requires pinned indexed vector LLBC"]
    fn checked_word_indices() {
        let input = std::fs::read(std::env::var_os("LLBC_VECTOR_INDEX").unwrap()).unwrap();
        let manifest=br#"{"roots":["lookup","at","shared"],"exports":[{"name":"lookup","function":0},{"name":"at","function":1},{"name":"shared","function":2}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile(&input, manifest).unwrap().unwrap();
        assert_eq!(
            unit.0.iter().map(Entry::action).collect::<Vec<_>>(),
            [Action::ReadArgument, Action::ReadArgument, Action::Read(0)]
        );
        for entry in &unit.0[..2] {
            let u = entry.core();
            let run = |i: u64, live: &mut Live| {
                u.execute_with_host(
                    FunctionId(0),
                    &[word(i)],
                    128,
                    &mut u.record_storage(),
                    live,
                )
            };
            let mut live = Live {
                length: 2,
                fail: false,
                wrong: false,
                trace: vec![],
                stored: vec![],
            };
            assert_eq!(
                run(2, &mut live),
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
            );
            assert_eq!(live.trace, ["len"]);
            live.length = 3;
            assert_eq!(run(2, &mut live), Ok(word(19)));
            assert_eq!(live.trace, ["len", "len", "read"]);
            live.fail = true;
            assert!(
                matches!(run(2,&mut live),Err(ExecutionError::HostFailure {error,..}) if error.message=="token")
            );
            live.fail = false;
            live.trace.clear();
            let max = u64::from(u32::MAX);
            live.length = max;
            assert_eq!(
                run(max, &mut live),
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
            );
            assert_eq!(live.trace, ["len"]);
            live.length = max + 1;
            if u.profile() == core_ir::PointerWidth::Bits64 {
                assert_eq!(run(max, &mut live), Ok(word(19)));
                assert_eq!(live.trace, ["len", "len", "read"]);
            } else {
                assert!(matches!(
                    run(max, &mut live),
                    Err(ExecutionError::HostResultOutOfRange(
                        core_ir::HostCapabilityId(0)
                    ))
                ));
                assert_eq!(live.trace, ["len", "len"]);
            }
        }
    }
}
