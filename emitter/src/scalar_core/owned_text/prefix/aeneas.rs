//! Closed specialization inputs for the private Aeneas proof driver. Reuse
//! the ordinary Pattern/StrSearcher authority and validate every occurrence
//! against the caller's own region table before emitting any evidence.
use super::*;
use crate::scalar_core::owned_text::Intrinsics;
use std::{env, fs, path::PathBuf};

const REFUSE: &str = "expected a closed standard borrowed string call";

fn references(
    node: &Value,
    owner: l::Id,
    bound: u64,
    methods: &BTreeMap<l::Id, &Target>,
    sites: &mut Vec<Value>,
) -> Result<()> {
    match node {
        Value::Array(values) => {
            for v in values {
                references(v, owner, bound, methods, sites)?;
            }
        }
        Value::Object(fields) => {
            if let Some(n) = node
                .pointer("/Call/call/func/Regular/kind/Fun")
                .and_then(Value::as_u64)
            {
                let id = usize::try_from(n).map_err(|_| REFUSE)?;
                if let Some(target) = methods.get(&id) {
                    let raw = &node["Call"]["call"]["func"]["Regular"];
                    let reference: l::FunctionRef =
                        serde_json::from_value(raw.clone()).map_err(|_| REFUSE)?;
                    target.check_args(&reference, bound)?;
                    if *raw != json!({"kind":{"Fun":n},"generics":reference.generics}) {
                        return Err(REFUSE.into());
                    }
                    sites.push(json!({"owner":owner,"call":raw}));
                }
            }
            for v in fields.values() {
                references(v, owner, bound, methods, sites)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn project(source: &l::Source, selected: &[l::Id]) -> Result<Value> {
    let authority = Intrinsics::identify(source)?;
    let mut methods = BTreeMap::new();
    let mut roles = BTreeMap::new();
    let mut sites = Vec::new();
    for (&id, target) in &authority.patterns {
        if !selected.contains(&id) {
            continue;
        }
        let target = target.as_ref().map_err(Clone::clone)?;
        let role = match target.method {
            Method::Prefix => "prefix",
            Method::Suffix => "suffix",
            Method::Split => "split",
            Method::Replace => "replace",
            Method::New | Method::Add => continue,
        };
        if roles.insert(role, id).is_some() {
            return Err(REFUSE.into());
        }
        methods.insert(id, target);
    }
    if roles.len() != 4 {
        return Err(REFUSE.into());
    }
    for &id in selected {
        let d = source
            .translated
            .fun_decls
            .get(id)
            .and_then(Option::as_ref)
            .filter(|f| f.def_id == id)
            .ok_or(REFUSE)?;
        if let Some(body) = d.body.get("Structured") {
            let bound = body["bound_body_regions"].as_u64().ok_or(REFUSE)?;
            references(&body["body"], id, bound, &methods, &mut sites)?;
        }
    }
    Ok(json!({"roles":roles,"sites":sites}))
}

#[test]
#[ignore = "requires selected original Charon, not the projected declarations"]
fn exact_borrowed_patterns() {
    let raw = fs::read(env::var_os("AENEAS_NAMED_INPUT").unwrap()).unwrap();
    let document: Value = serde_json::from_slice(&raw).unwrap();
    let source: l::Source = serde_json::from_slice(&raw).unwrap();
    assert_eq!(source.charon_version, "0.1.336");
    assert_eq!(source.translated.preset, "Aeneas");
    assert!(!source.has_errors);
    let selected: Vec<_> = document["translated"]["ordered_decls"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|d| d["Fun"]["NonRec"].as_u64())
        .map(|i| usize::try_from(i).unwrap())
        .collect();
    let checked = project(&source, &selected).unwrap();
    let sites = checked["sites"].as_array().unwrap();
    let id = sites[0]["owner"].as_u64().unwrap() as usize;
    let mut forged = source;
    forged.translated.fun_decls[id].as_mut().unwrap().body["Structured"]["bound_body_regions"] =
        json!(0);
    assert_eq!(project(&forged, &selected).unwrap_err(), CALL);
    let file = PathBuf::from(env::var_os("AENEAS_PATTERN_PLAN").unwrap());
    assert!(!file.exists());
    fs::write(file, serde_json::to_vec(&checked).unwrap()).unwrap();
}
