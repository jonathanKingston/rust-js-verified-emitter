//! Replay the proved Aeneas Set All helper at the original Change call site.
use super::replay_test::{module, read, sha};
use crate::{
    aeneas_drain::LayoutTables,
    aeneas_set_all::{FunctionalReplay, SetAllArtifacts, SourceFiles, prepare_set_all},
    llbc as l,
    llbc_unit::{LoweredLlbc, PrivateDependencies, lower_configured},
};
use core_ir as c;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

const CHANGE: &str = "TodoMvcModel.change";
const CLOSEST: &str = "TodoMvcModel.js_dom.Event.closest";
const CHECKED: &str = "TodoMvcModel.js_dom.dom_checked";
const SET_ALL: &str = "TodoMvcModel.todo.set_all";
const APPLY: &str = "TodoMvcModel.apply";
const SELECTOR: &str = ".toggle-all";

fn declaration(source: &l::Source, rust_path: &[&str]) -> l::Id {
    let ids: Vec<_> = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter_map(|decl| {
            decl.item_meta
                .name
                .iter()
                .map(l::PathPart::ident)
                .eq(rust_path.iter().copied().map(Some))
                .then_some(decl.def_id)
        })
        .collect();
    let [id] = ids[..] else {
        panic!("expected one original declaration at {rust_path:?}");
    };
    id
}

fn set_all_site(
    unit: &LoweredLlbc<'_>,
    position: usize,
    closest_callee: c::FunctionId,
    checked: c::HostCapabilityId,
) -> Option<c::FunctionId> {
    let dispatch = &unit.functions[1];
    let c::Terminator::Branch { yes, .. } = &dispatch.blocks[position].terminator else {
        return None;
    };
    let [arm] = dispatch.blocks[yes.target.0].instructions.as_slice() else {
        return None;
    };
    let c::Operation::Call { function, .. } = arm.operation else {
        return None;
    };
    let change = &unit.functions[function.0];
    let [selector, closest] = change.blocks[0].instructions.as_slice() else {
        return None;
    };
    let c::Operation::Literal(c::Value::Str(selector)) = &selector.operation else {
        return None;
    };
    let c::Terminator::MatchOptionalRecord { option, some, .. } = &change.blocks[0].terminator
    else {
        return None;
    };
    let c::Operation::Call {
        function: adapter, ..
    } = closest.operation
    else {
        return None;
    };
    let [adapter] = unit.functions.get(adapter.0)?.blocks.as_slice() else {
        return None;
    };
    if selector.as_ref() != SELECTOR
        || *option != closest.result
        || !matches!(adapter.instructions.last()?.operation,
            c::Operation::Call { function, .. } if function == closest_callee)
    {
        return None;
    }
    let hit = &change.blocks[some.target.0];
    let [capture, raw, read_checked, mutate] = hit.instructions.as_slice() else {
        return None;
    };
    let c::Operation::HostCall { capability, .. } = capture.operation else {
        return None;
    };
    let abi = unit.targets.external.as_ref()?;
    if !abi.capabilities.iter().any(|item| {
        item.id == capability
            && matches!(
                item.effect,
                c::ExternalEffect::CaptureRecord {
                    parent_access: c::RecordAccess::ReadWrite,
                    access: c::RecordAccess::ReadWrite,
                    ..
                }
            )
    }) || !matches!(raw.operation, c::Operation::RecordField { .. })
        || !matches!(
            &read_checked.operation,
            c::Operation::HostCall { capability, arguments }
                if *capability == checked && arguments == &[raw.result]
        )
    {
        return None;
    }
    let c::Operation::Call {
        function,
        arguments,
    } = &mutate.operation
    else {
        return None;
    };
    let c::Terminator::Jump(apply) = &hit.terminator else {
        return None;
    };
    let [share, apply_call] = change.blocks[apply.target.0].instructions.as_slice() else {
        return None;
    };
    if arguments != &[capture.result, read_checked.result]
        || apply.arguments.last() != Some(&mutate.result)
        || !matches!(share.operation, c::Operation::HostCall { .. })
        || !matches!(&apply_call.operation,
            c::Operation::Call { arguments, .. } if arguments.first() == Some(&share.result))
    {
        return None;
    }
    Some(*function)
}

#[test]
#[ignore = "requires retained unchanged TodoMVC LLBC, authorized browser bindings and replayed Lean source checks"]
fn aeneas_set_all_uses_the_original_live_change_caller() {
    let folder = PathBuf::from(std::env::var_os("AENEAS_CHANGE_SET_ALL_ARTIFACTS").unwrap());
    let plan: Value = serde_json::from_slice(&read(&folder.join("checked-inputs.json"))).unwrap();
    let input = |key: &str| {
        let bytes = read(Path::new(plan[key]["path"].as_str().unwrap()));
        assert_eq!(sha(&bytes), plan[key]["sha256"].as_str().unwrap(), "{key}");
        bytes
    };
    let llbc = input("llbc");
    let lean = input("lean");
    let object = input("lean_object");
    let roles: Value = serde_json::from_slice(&input("change_roles")).unwrap();
    let witness = input("set_all_witness");
    let set_all_replay = input("set_all_replay");
    let original = SourceFiles {
        lean: &lean,
        lean_object: &object,
        llbc: &llbc,
    };
    let replay = FunctionalReplay {
        witness: &set_all_replay,
    };
    let set_all = prepare_set_all(
        SetAllArtifacts {
            witness: &witness,
            source: original,
        },
        replay,
    )
    .unwrap();
    for (key, val) in [
        ("declaration", json!("TodoMvcModel.todo.toggle")),
        ("vectorField", json!(1)),
    ] {
        let mut tampered: Value = serde_json::from_slice(&witness).unwrap();
        tampered[key] = val;
        let tampered = serde_json::to_vec(&tampered).unwrap();
        assert!(
            prepare_set_all(
                SetAllArtifacts {
                    witness: &tampered,
                    source: original
                },
                FunctionalReplay {
                    witness: &set_all_replay
                }
            )
            .is_err()
        );
    }

    let source: l::Source = serde_json::from_slice(&llbc).unwrap();
    let bindings = input("bindings");
    let approved = crate::llbc_host_capabilities::resolve(&source, &bindings).unwrap();
    let profile = source.translated.pointer_width().unwrap();
    let roots = ["mount", "on_event", "unmount"].map(str::to_owned);
    let assemble = || {
        lower_configured(
            &source,
            &roots,
            profile,
            &approved,
            true,
            Some(&BTreeSet::from([0, 1, 2])),
            PrivateDependencies::default(),
        )
        .unwrap()
    };
    let (ordinary_js, ordinary_dts) = module(assemble(), profile);
    let mut unit = assemble();
    let root = declaration(&source, &["todomvc", "on_event"]);
    let on_event = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| decl.def_id == root)
        .unwrap();
    let checked_source = super::check(&source, on_event, &unit.records, &approved).unwrap();
    let change = &checked_source.arms.change;
    let mutations = &checked_source.arms.mutations;
    let role_check = |actual: &Value| {
        *actual
            == json!({
                "format": "aeneas-change-set-all-v1",
                "root": "TodoMvcModel.on_event",
                "tag": change.tag,
                "caller": CHANGE,
                "closest": CLOSEST,
                "selector": SELECTOR.as_bytes(),
                "checked": CHECKED,
                "mutation": set_all.declaration(),
                "apply": APPLY,
            })
    };
    assert!(role_check(&roles));
    for (key, val) in [
        ("tag", json!(0)),
        ("selector", json!(b".toggle")),
        ("checked", json!("TodoMvcModel.js_dom.dom_value")),
        ("mutation", json!("TodoMvcModel.todo.toggle")),
        ("apply", json!("TodoMvcModel.view.render")),
    ] {
        let mut tampered = roles.clone();
        tampered[key] = val;
        assert!(!role_check(&tampered), "{key}");
    }
    assert_eq!(set_all.declaration(), SET_ALL);
    assert_eq!(
        change.declaration,
        declaration(&source, &["todomvc", "change"])
    );
    assert_eq!(
        mutations.set_all_declaration,
        declaration(&source, &["todomvc", "todo", "set_all"])
    );
    assert_eq!(
        checked_source.apply_declaration,
        declaration(&source, &["todomvc", "apply"])
    );
    let host_id = declaration(&source, &["js_dom", "dom_checked"]);
    let getter = unit.records.host_signatures[&host_id].capability;
    let select = checked_source
        .dispatch
        .prefix
        .arms
        .iter()
        .position(|arm| arm.tag == change.tag)
        .unwrap();
    let closest = unit.calls[&checked_source.arms.helpers.closest].function;
    let function = set_all_site(&unit, select, closest, getter)
        .expect("original capture, getter, Set All, Apply");
    assert!(set_all_site(&unit, select, closest, c::HostCapabilityId(usize::MAX)).is_none());
    assert!(set_all_site(&unit, select, c::FunctionId(usize::MAX), getter).is_none());
    let roles = checked_source.view.roles();
    let layouts = LayoutTables {
        record_ids: &BTreeMap::from([
            (
                "TodoMvcModel.todo.Model".into(),
                unit.records.ids[&roles.model],
            ),
            (
                "TodoMvcModel.todo.Task".into(),
                unit.records.ids[&roles.task],
            ),
        ]),
        enum_ids: &BTreeMap::from([(
            "TodoMvcModel.todo.Filter".into(),
            unit.records
                .enums
                .selected_layout(roles.filter_type)
                .unwrap(),
        )]),
        records: &unit.records.layouts,
        enums: &unit.records.enums.layouts,
    };

    // Replay the same allocation prefix and keep the original capability IDs.
    // Exact comparison below covers the complete bytes, including the caller.
    let old = &unit.functions[function.0];
    let effects: BTreeSet<_> = old
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| match instruction.operation {
            c::Operation::HostCall { capability, .. } => Some(capability.0),
            _ => None,
        })
        .collect();
    let start = *effects.first().unwrap();
    let end = effects.last().unwrap() + 1;
    assert!(effects.iter().copied().eq(start..end));
    let abi = unit.targets.external.as_ref().unwrap();
    let mut prefix = unit.capabilities[..start].to_vec();
    let mut replay_abi = c::ExternalAbi {
        roots: abi.roots.clone(),
        capabilities: abi
            .capabilities
            .iter()
            .copied()
            .filter(|item| item.id.0 < start)
            .collect(),
    };
    let replacement = set_all
        .lower(&layouts, function, &mut prefix, &mut replay_abi)
        .unwrap();
    assert_eq!(replacement.parameters, old.parameters);
    assert_eq!(replacement.result, old.result);
    assert_eq!(prefix, unit.capabilities[..end]);
    assert!(
        replay_abi
            .capabilities
            .iter()
            .eq(abi.capabilities.iter().filter(|item| item.id.0 < end))
    );
    unit.functions[function.0] = replacement;
    let (replayed_js, replayed_dts) = module(unit, profile);
    assert_eq!(replayed_js.as_bytes(), ordinary_js.as_bytes());
    assert_eq!(replayed_dts.as_bytes(), ordinary_dts.as_bytes());

    fs::write(folder.join("todo-dom.mjs"), &replayed_js).unwrap();
    fs::write(folder.join("todo-dom.d.mts"), &replayed_dts).unwrap();
    let result = json!({
        "scope": "Aeneas Set All helper on unchanged Change .toggle-all using the checked LLBC caller, Apply and renderer",
        "jsSha256": sha(replayed_js.as_bytes()),
        "declarationsSha256": sha(replayed_dts.as_bytes()),
        "setAllFunction": function.0,
        "exactOrdinaryCoreOxcBytes": true,
    });
    fs::write(folder.join("core-oxc.json"), result.to_string()).unwrap();
}
