use super::*;
use crate::scalar_core::RecordContext;
use core_ir as c;
use std::{fs, path::Path};

fn find(source: &l::Source) -> &l::Declaration {
    source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some("view"))
        .unwrap()
}

fn context<'a>(source: &'a l::Source, decl: &l::Declaration) -> RecordContext<'a> {
    let body = &decl.body["Structured"];
    let model =
        id(&decl.signature["inputs"][0]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"]).unwrap();
    let page = id(&decl.signature["output"]["Untagged"]["Adt"]["id"]).unwrap();
    let definition = |id| {
        source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|d| d.def_id == id)
            .unwrap()
    };
    let task = id(&definition(model).kind["Struct"][0]["ty"]["Untagged"]["Adt"]["generics"]["types"][0]
        ["Untagged"]["Adt"]["id"]).unwrap();
    let mut context = RecordContext {
        ids: BTreeMap::from([
            (task, c::RecordId(0)),
            (model, c::RecordId(1)),
            (page, c::RecordId(2)),
        ]),
        layouts: vec![c::RecordLayout { fields: vec![] }; 3],
        enums: Enums::identify(source),
        vectors: Intrinsics::identify(source).unwrap(),
        owned_text: owned_text::Intrinsics::identify(source).unwrap(),
        shared_profile: Some(source.translated.pointer_width().unwrap()),
        ..RecordContext::default()
    };
    for nominal in [task, model, page] {
        for field in definition(nominal).kind["Struct"].as_array().unwrap() {
            if let l::Type::Adt(adt) = parsed_type(&field["ty"]).unwrap().get() {
                context.enums.select(adt).unwrap();
            }
        }
    }
    for nominal in [task, model, page] {
        let fields = definition(nominal).kind["Struct"]
            .as_array()
            .unwrap()
            .iter()
            .map(|field| {
                let ty = parsed_type(&field["ty"]).unwrap();
                c::RecordField {
                    name: field["name"].as_str().unwrap().into(),
                    ty: context.ty(ty.get()).unwrap(),
                }
            })
            .collect();
        context.layouts[context.ids[&nominal].0] = c::RecordLayout { fields };
    }
    assert_eq!(body["locals"]["arg_count"], 1);
    context.storage_plans.insert(
        decl.def_id,
        crate::llbc_storage_plan::FunctionPlan::traversal_test(decl.def_id, model, page),
    );
    context
}

fn certify(source: &l::Source, decl: &l::Declaration) -> Result<Conditional> {
    let mut ctx = context(source, decl);
    check(source, decl, &ctx.vectors, &ctx.owned_text, &mut ctx.enums)
}

fn run(path: &Path, exact: bool) {
    let bytes = fs::read(path).unwrap();
    let source: l::Source = serde_json::from_slice(&bytes).unwrap();
    let declaration = find(&source);
    let ctx = context(&source, declaration);
    let baseline = crate::scalar_core::lower_raw(declaration, &BTreeMap::new(), &ctx)
        .err()
        .expect("current standalone producer must still require the checked path");
    if exact {
        assert_eq!(baseline, "Vec::len cleanup termination mismatch");
    }
    let witness = certify(&source, declaration).unwrap();
    assert_eq!(witness.premise.maximum_length, u32::MAX);
    if exact {
        assert_eq!(witness.length.statement_id, 2833);
        assert_eq!(witness.index.statement_id, 2863);
        assert_eq!(witness.active_increment.statement_id, 2872);
        assert_eq!(witness.enum_switch.statement_id, 2892);
        assert_eq!(witness.clone_target, 123);
        assert_eq!(witness.append.statement_id, 2938);
    }
    let loop_path = format!(
        "/body/Structured/body/statements/{}/kind/Loop/statements",
        witness.traversal.position
    );
    let selector = format!(
        "{loop_path}/{}/kind/Switch/data",
        witness.enum_switch.position
    );
    let bool_branch = format!(
        "{loop_path}/{}/kind/Switch/data",
        witness.selection_switch.position
    );
    let length_cleanup = format!(
        "{loop_path}/{}/kind/Call/on_unwind",
        witness.length.position
    );
    let index = format!("{loop_path}/{}/kind/Call/call", witness.index.position);
    let increment = format!(
        "{loop_path}/{}/kind/Assign/1/BinaryOp/0",
        witness.increment.position
    );
    let cleanup = format!(
        "{loop_path}/{}/kind/Switch/branches/0/statements/{}/kind/Call/on_unwind",
        witness.selection_switch.position, witness.append.position
    );
    let cases = [
        (format!("{selector}/fallback"), json!(0)),
        (format!("{selector}/branches/0/1"), json!(1)),
        (format!("{bool_branch}/branches/0/1"), json!(0)),
        (
            format!("{length_cleanup}/statements/0/kind/Drop/on_unwind/statements/0/kind"),
            json!({"StorageDead":1}),
        ),
        (format!("{index}/args/1/Move/kind/Local"), json!(1)),
        (increment, json!({"Add":"Wrap"})),
        (
            format!("{cleanup}/statements/1/kind/Drop/place/kind/Local"),
            json!(1),
        ),
    ];
    for (pointer, replacement) in cases {
        let mut raw: Value = serde_json::from_slice(&bytes).unwrap();
        let functions = raw["translated"]["fun_decls"].as_array_mut().unwrap();
        let original = functions
            .iter_mut()
            .find(|d| d["def_id"] == declaration.def_id)
            .unwrap();
        let atom = original.pointer_mut(&pointer).unwrap();
        assert_ne!(*atom, replacement);
        *atom = replacement;
        let mutant: l::Source = serde_json::from_value(raw).unwrap();
        assert!(
            certify(&mutant, find(&mutant)).is_err(),
            "accepted {pointer}"
        );
    }

    let mut raw: Value = serde_json::from_slice(&bytes).unwrap();
    let helper = raw["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|d| d["def_id"] == witness.clone_target)
        .unwrap();
    let helper_body = helper["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap();
    let first = helper_body
        .iter_mut()
        .find(|row| row["kind"].get("Assign").is_some())
        .unwrap();
    first["kind"]["Assign"][1]["Use"][0]["Copy"][0]["kind"]["Projection"][1]["Field"][1] = json!(2);
    let mutant: l::Source = serde_json::from_value(raw).unwrap();
    assert!(
        certify(&mutant, find(&mutant)).is_err(),
        "accepted an unrelated clone field"
    );
}

#[test]
#[ignore = "requires retained TodoMVC and two fresh pinned filtered vector extractions"]
fn original_conditional_producer_has_closed_source_witness() {
    run(
        Path::new(&std::env::var_os("LLBC_FILTERED_VEC_ACTUAL").unwrap()),
        true,
    );
    let fresh = std::env::var_os("LLBC_FILTERED_VEC_FIXTURE").unwrap();
    for target in ["host.llbc", "wasm32.llbc"] {
        run(&Path::new(&fresh).join(target), false);
    }
}
