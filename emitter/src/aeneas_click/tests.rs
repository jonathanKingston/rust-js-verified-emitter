use super::*;
use backend_js::{
    CheckedExternalTargets, CheckedOwnedRecordImport, CheckedWireImport, CheckedWireTargets,
    HostImport, WireFieldTarget,
};
use serde_json::Value;
use sha2::{Digest, Sha256};

#[test]
#[ignore = "requires the unchanged browser app and independently replayed source roles"]
fn unchanged_aeneas_click_emits_with_real_selectors_and_live_removal() {
    let read = |name| std::fs::read(std::env::var_os(name).unwrap()).unwrap();
    let (
        lean,
        lean_object,
        llbc,
        bindings,
        apply_replay,
        dispatch_replay,
        removal_replay,
        click,
        ir,
    ) = (
        read("AENEAS_APPLY_LEAN"),
        read("AENEAS_APPLY_OLEAN"),
        read("LLBC_LIVE_SNAPSHOT_ACTUAL"),
        read("LLBC_APPLY_BINDINGS"),
        read("AENEAS_LIVE_APPLY_WITNESS"),
        read("AENEAS_DISPATCH_WITNESS"),
        read("AENEAS_INDEXED_REMOVAL_WITNESS"),
        read("AENEAS_LIVE_CLICK_WITNESS"),
        read("AENEAS_LIVE_CLICK_IR"),
    );
    assert_eq!(
        format!("{:x}", Sha256::digest(&ir)),
        "0e72ae9bb59676ca115afee5b9d4c7457f900ffcc439ecbc5fa4142517487f3d"
    );
    let files = SourceFiles {
        lean: &lean,
        lean_object: &lean_object,
        llbc: &llbc,
        bindings: &bindings,
    };
    let apply = crate::aeneas_apply::prepare(&apply_replay, &apply_replay, files).unwrap();
    use crate::aeneas_event_prefix::{DispatchArtifacts, FunctionalReplay, prepare_dispatch};
    let dispatch = prepare_dispatch(
        DispatchArtifacts {
            witness: &dispatch_replay,
            lean: &lean,
            lean_object: &lean_object,
            llbc: &llbc,
        },
        FunctionalReplay {
            witness: &dispatch_replay,
        },
    )
    .unwrap();
    let removal = crate::aeneas_indexed_removal::prepare(
        &removal_replay,
        &removal_replay,
        aeneas_set_all::SourceFiles {
            lean: &lean,
            lean_object: &lean_object,
            llbc: &llbc,
        },
    )
    .unwrap();
    let checked = prepare(&click, &click, files, &dispatch, &apply, &removal).unwrap();
    let mut wrong: Value = serde_json::from_slice(&click).unwrap();
    wrong["clearSelector"] = wrong["destroySelector"].clone();
    let wrong = serde_json::to_vec(&wrong).unwrap();
    assert!(prepare(&wrong, &wrong, files, &dispatch, &apply, &removal).is_err());

    let ir: Value = serde_json::from_slice(&ir).unwrap();
    let ir = &ir["private_aeneas_result"];
    let roots = [
        "matches",
        "target_id",
        "view.required",
        "js_dom.optional_element",
        "view.remove_remaining",
        "view.child",
        "js_dom.Element.id",
        "js_dom.Element.append",
        "js_dom.Element.insert_before",
        "js_dom.Element.next_element_sibling",
        "js_dom.Element.remove_node",
    ]
    .map(|name| format!("TodoMvcModel.{name}"));
    let record_ids = ir["records"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .map(|(i, record)| (record["name"].as_str().unwrap().to_owned(), c::RecordId(i)))
        .collect::<BTreeMap<_, _>>();
    let enum_ids = ir["enums"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .map(|(i, layout)| (layout["name"].as_str().unwrap().to_owned(), c::EnumId(i)))
        .collect::<BTreeMap<_, _>>();
    let declarations = roots
        .iter()
        .enumerate()
        .map(|(i, name)| (name.clone(), c::FunctionId(i)))
        .collect::<BTreeMap<_, _>>();
    let source: l::Source = serde_json::from_slice(&llbc).unwrap();
    let bytes = serde_json::to_vec(ir).unwrap();
    let (program, capabilities, targets) =
        crate::aeneas_core::lower_private_host_helpers(&bytes, &roots, &source, &bindings).unwrap();
    let mut registry = Registry {
        program,
        capabilities,
        targets,
        declarations,
        profile: c::PointerWidth::Bits64,
        record_ids: &record_ids,
        enum_ids: &enum_ids,
    };
    let renderer = apply.append_renderer_to(&mut registry, files).unwrap();
    let save = apply.append_save_to(&mut registry).unwrap();
    let live_apply = apply.append_to(&mut registry, save, renderer).unwrap();
    let removal = removal.append_to(&mut registry).unwrap();
    let original = registry
        .declarations
        .remove(&checked.plan.target_id)
        .unwrap();
    let before = registry.program.functions.len();
    assert!(
        checked
            .append_to(
                &mut registry,
                live_apply,
                LinkedRemoval {
                    clear: removal.clear,
                    remove: removal.remove,
                }
            )
            .is_err()
    );
    assert_eq!(registry.program.functions.len(), before);
    registry
        .declarations
        .insert(checked.plan.target_id.clone(), original);
    let root = checked
        .append_to(&mut registry, live_apply, removal)
        .unwrap()
        .function;

    let layouts = LayoutTables {
        record_ids: &record_ids,
        enum_ids: &enum_ids,
        records: &registry.program.records,
        enums: &registry.program.enums,
    };
    let (app, event) = dispatch.resolve_layouts(&layouts).unwrap();
    let app = c::Type::External(c::ExternalType::Record {
        record: app,
        access: RW,
    });
    let wrapper = c::FunctionId(registry.program.functions.len());
    registry.program.functions.push(c::Function {
        parameters: vec![app, U32],
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: vec![(c::ValueId(0), app), (c::ValueId(1), U32)],
            instructions: vec![
                crate::external_core::instruction(
                    2,
                    c::Operation::Record {
                        record: event,
                        fields: vec![c::ValueId(1)],
                    },
                ),
                crate::external_core::call(3, root, &[0, 2]),
            ],
            terminator: c::Terminator::Return(c::ValueId(3)),
        }],
    });
    let mut abi = registry.targets.external.take().unwrap();
    abi.roots.push(wrapper);
    let effects = abi
        .capabilities
        .iter()
        .map(|effect| effect.id)
        .collect::<Vec<_>>();
    let unit = c::CompilationUnit::validate_with_external_hosts(
        registry.program.functions,
        vec![c::Export {
            name: "checked_click".into(),
            function: wrapper,
        }],
        registry.profile,
        registry.program.records,
        registry.program.enums,
        registry.capabilities,
        abi.clone(),
    )
    .unwrap();
    let targets = registry.targets;
    let imports = targets
        .imports
        .iter()
        .map(|binding| HostImport {
            capability: binding.capability,
            specifier: &binding.specifier,
            exported_name: &binding.exported_name,
        })
        .collect::<Vec<_>>();
    let owned = targets
        .owned_imports
        .iter()
        .map(|binding| CheckedOwnedRecordImport {
            capability: binding.capability,
            specifier: &binding.specifier,
            exported_name: &binding.exported_name,
        })
        .collect::<Vec<_>>();
    let wire = targets
        .wire_imports
        .iter()
        .map(|binding| CheckedWireImport {
            capability: binding.capability,
            specifier: &binding.specifier,
            exported_name: &binding.exported_name,
        })
        .collect::<Vec<_>>();
    let fields = targets
        .wire_fields
        .iter()
        .map(|field| WireFieldTarget {
            capability: field.capability,
            field: field.field,
        })
        .collect::<Vec<_>>();
    let generated = backend_js::lower_unit_with_external_targets(
        &unit,
        &imports,
        &owned,
        Some(CheckedWireTargets {
            imports: &wire,
            fields: &fields,
        }),
        CheckedExternalTargets {
            roots: &abi.roots,
            effects: &effects,
        },
    )
    .unwrap();
    let declarations = crate::declarations::emit(&unit).unwrap();
    if let Some(out) = std::env::var_os("AENEAS_LIVE_CLICK_OUT") {
        let out = std::path::PathBuf::from(out);
        std::fs::write(out.join("checked-click.mjs"), generated.source()).unwrap();
        std::fs::write(out.join("checked-click.d.mts"), declarations).unwrap();
    }
}
