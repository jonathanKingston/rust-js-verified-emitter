//! Closed LLBC dependency discovery; the legacy single-function CLI stays separate.
mod record_traits;
use crate::{
    llbc as l,
    scalar_core::{
        CallSignature, RecordContext, byte_slices, direct_call, fieldless_enums, lower_raw,
        owned_text, scan_planned, storage, ty, vectors,
    },
};
use core_ir as c;
use std::collections::BTreeMap;
type Result<T> = std::result::Result<T, String>;
/// Selected roots retain their manifest indices. Reachable dependencies are
/// appended once by declaration ID, including back-edges for recursive groups.
pub fn lower_unit(
    source: &l::Source,
    roots: &[String],
    profile: c::PointerWidth,
) -> Result<crate::compilation::Program> {
    let mut declarations = BTreeMap::new();
    for declaration in source.translated.fun_decls.iter().flatten() {
        if declarations
            .insert(declaration.def_id, declaration)
            .is_some()
        {
            return Err("duplicate LLBC function identity".into());
        }
    }
    let byte_intrinsics = byte_slices::identify(source)?;
    let mut promoted_globals = BTreeMap::new();
    for global in source.translated.global_decls.iter().flatten() {
        if promoted_globals.insert(global.def_id, global).is_some() {
            return Err("duplicate LLBC global identity".into());
        }
    }
    let mut records = RecordContext {
        shared_profile: Some(profile),
        byte_intrinsics,
        owned_text: owned_text::Intrinsics::identify(source)?,
        vectors: vectors::Intrinsics::identify(source)?,
        enums: fieldless_enums::Enums::identify(source),
        promoted_globals,
        ..RecordContext::default()
    };
    let mut order = vec![];
    for root in roots {
        let matches: Vec<_> = declarations
            .values()
            .filter(|d| {
                d.item_meta.is_local
                    && !d.item_meta.is_extern
                    && d.src == "Normal"
                    && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(root.as_str())
            })
            .collect();
        if matches.len() != 1 {
            return Err("LLBC root must resolve uniquely".into());
        }
        order.push(matches[0].def_id);
    }
    // Only selected roots that contain nominal record references enter the
    // narrower capability planner. Ordinary scalar/slice/owned-text units keep
    // their unchanged discovery and admission path.
    fn record_reference(ty: &l::Type) -> bool {
        matches!(ty,l::Type::Ref(_,inner,_) if matches!(inner.get(),l::Type::Adt(adt) if adt.builtin.is_none()))
    }
    let needs_storage=order.iter().any(|id| {
        let declaration=declarations[id];
        serde_json::from_value::<l::Body>(declaration.body.clone()).ok().is_some_and(|body| {
            matches!(body,l::Body::Structured(body) if body.locals.locals.iter().any(|local|record_reference(local.ty.get())))
        })
    });
    if needs_storage {
        let plan = crate::llbc_storage_plan::analyze_for_lowering(source, &order)?;
        records.storage_plans = plan
            .functions
            .into_iter()
            .map(|p| (p.declaration, p))
            .collect();
    }
    let mut ids: BTreeMap<_, _> = order
        .iter()
        .enumerate()
        .map(|(index, id)| (*id, c::FunctionId(index)))
        .collect();
    let mut index = 0;
    while index < order.len() {
        if order.len() > 256 {
            return Err("scalar function budget exceeded".into());
        }
        let declaration = declarations
            .get(&order[index])
            .ok_or("unknown LLBC callee")?;
        if !declaration.item_meta.is_local
            || declaration.item_meta.is_extern
            || (declaration.src != "Normal"
                && !records.storage_plans.contains_key(&declaration.def_id))
        {
            return Err("scalar Core requires local normal callees".into());
        }
        let l::Body::Structured(body) = serde_json::from_value(declaration.body.clone())
            .map_err(|e| format!("LLBC dependency body: {e}"))?
        else {
            return Err("scalar Core requires structured body".into());
        };
        scan_planned(
            &body.body,
            &records,
            records.storage_plans.contains_key(&declaration.def_id),
        )?;
        fn discover(
            block: &l::Block,
            order: &mut Vec<l::Id>,
            ids: &mut BTreeMap<l::Id, c::FunctionId>,
            records: &RecordContext<'_>,
            planned: bool,
        ) -> Result<()> {
            for statement in &block.statements {
                match &statement.kind {
                    l::StatementKind::Call(call) => {
                        if records.vectors.validate_new_call(call)?
                            || records.owned_text.validate_from_str_call(call)?
                            || byte_slices::intrinsic(call, &records.byte_intrinsics)?.is_some()
                        {
                            continue;
                        }
                        let id = if planned {
                            storage::discover_call(call)?
                        } else {
                            direct_call(call)?
                        };
                        if let std::collections::btree_map::Entry::Vacant(entry) = ids.entry(id) {
                            entry.insert(c::FunctionId(order.len()));
                            order.push(id);
                        }
                    }
                    l::StatementKind::Loop(body) => discover(body, order, ids, records, planned)?,
                    l::StatementKind::Switch(switch) => {
                        for branch in &switch.branches {
                            discover(branch, order, ids, records, planned)?;
                        }
                    }
                    _ => {}
                }
            }
            Ok(())
        }
        discover(
            &body.body,
            &mut order,
            &mut ids,
            &records,
            records.storage_plans.contains_key(&declaration.def_id),
        )?;
        index += 1;
    }
    let mut types = BTreeMap::new();
    for declaration in source.translated.type_decls.iter().flatten() {
        if types.insert(declaration.def_id, declaration).is_some() {
            return Err("duplicate LLBC type identity".into());
        }
    }
    fn collect_type(
        t: &l::Type,
        types: &BTreeMap<l::Id, &l::TypeDeclaration>,
        records: &mut RecordContext,
        pending: &mut Vec<l::Id>,
    ) -> Result<()> {
        if !records.storage_plans.is_empty()
            && let l::Type::Ref(_, inner, _) = t
        {
            return collect_type(inner.get(), types, records, pending);
        }
        if let Some(element) = records.vectors.element(t)? {
            return collect_type(element.get(), types, records, pending);
        }
        if ty(t).is_ok() || records.owned_text.is_string(t) {
            return Ok(());
        }
        let l::Type::Adt(adt) = t else {
            return Err("record/scalar frontend refuses reference or unsupported type".into());
        };
        if records.enums.select(adt)? {
            return Ok(());
        }
        if adt.builtin.is_some() || adt.generics.values().any(|v| !v.is_empty()) {
            return Err("unsupported generic or builtin record".into());
        }
        if !types.contains_key(&adt.id) {
            return Err("unknown LLBC record identity".into());
        }
        if let std::collections::btree_map::Entry::Vacant(entry) = records.ids.entry(adt.id) {
            entry.insert(c::RecordId(pending.len()));
            pending.push(adt.id);
        }
        Ok(())
    }
    let mut pending = vec![];
    for id in &order {
        let declaration = declarations[id];
        let signature: l::Signature =
            serde_json::from_value(declaration.signature.clone()).map_err(|e| e.to_string())?;
        for t in signature
            .inputs
            .iter()
            .chain(std::iter::once(&signature.output))
        {
            collect_type(t.get(), &types, &mut records, &mut pending)?;
        }
        let l::Body::Structured(body) =
            serde_json::from_value(declaration.body.clone()).map_err(|e| e.to_string())?
        else {
            return Err("expected structured body".into());
        };
        let plan = byte_slices::Plan::build(&body, &declaration.body, &records.byte_intrinsics)?;
        for local in &body.locals.locals {
            if plan.locals.contains(&local.index) {
                continue;
            }
            collect_type(local.ty.get(), &types, &mut records, &mut pending)?;
        }
    }
    let mut index = 0;
    while index < pending.len() {
        if pending.len() > 256 {
            return Err("record layout budget exceeded".into());
        }
        let declaration = types[&pending[index]];
        if !declaration.item_meta.is_local
            || declaration.item_meta.is_extern
            || declaration.generics.values().any(|v| !v.is_empty())
        {
            return Err("record requires a local nongeneric struct".into());
        }
        let l::RecordKind::Struct(fields) = serde_json::from_value(declaration.kind.clone())
            .map_err(|e| format!("record shape: {e}"))?;
        let mut layout = vec![];
        for field in fields {
            if field.name == "__proto__" {
                return Err("unsupported record field __proto__".into());
            }
            // Field labels follow the legacy Rust-property spelling policy,
            // not the stricter binding/export policy: `type` is valid data.
            let mut characters = field.name.chars();
            if !characters
                .next()
                .is_some_and(|c| c == '_' || c.is_ascii_alphabetic())
                || !characters.all(|c| c == '_' || c.is_ascii_alphanumeric())
            {
                return Err("unsupported record field spelling".into());
            }
            collect_type(field.ty.get(), &types, &mut records, &mut pending)?;
            let ty = records.ty(field.ty.get())?;
            if matches!(ty, c::Type::Unit | c::Type::ByteSlice | c::Type::Str) {
                return Err("record fields must be unsigned/bool or admitted records".into());
            }
            layout.push(c::RecordField {
                name: field.name,
                ty,
            });
        }
        records.layouts.push(c::RecordLayout { fields: layout });
        index += 1;
    }
    // A record destructor/trait implementation is not a plain product value.
    // Retain the existing record subset's trait refusal even if its method body
    // is not in the selected normal-function call graph. Ignore generated glue.
    if !records.ids.is_empty() {
        record_traits::validate_trait_table(source, &records)?;
        fn uses_record(ty: &l::Type, records: &RecordContext) -> Result<bool> {
            Ok(match ty {
                l::Type::Adt(adt) => {
                    if records.ids.contains_key(&adt.id) {
                        true
                    } else {
                        let mut found = false;
                        for argument in adt.generics.get("types").into_iter().flatten() {
                            let ty: l::Untagged<l::Type> = serde_json::from_value(argument.clone())
                                .map_err(|e| e.to_string())?;
                            found |= uses_record(ty.get(), records)?;
                        }
                        found
                    }
                }
                l::Type::Ref(_, inner, _)
                | l::Type::Array(inner, ..)
                | l::Type::Slice(inner, _) => uses_record(inner.get(), records)?,
                _ => false,
            })
        }
        for declaration in declarations.values().filter(|d| d.item_meta.is_local) {
            if declaration
                .item_meta
                .name
                .last()
                .is_some_and(l::PathPart::drop_glue)
            {
                continue;
            }
            if let Some(method) = declaration.src.get("TraitImpl") {
                let method: l::TraitMethodSource =
                    serde_json::from_value(method.clone()).map_err(|e| e.to_string())?;
                let self_type = method
                    .trait_ref
                    .generics
                    .get("types")
                    .and_then(|types| types.first())
                    .ok_or("missing trait Self type")?;
                let self_type: l::Untagged<l::Type> =
                    serde_json::from_value(self_type.clone()).map_err(|e| e.to_string())?;
                if uses_record(self_type.get(), &records)? {
                    return Err(
                        "trait implementations on admitted records require separate lowering"
                            .into(),
                    );
                }
            }
        }
    }
    let calls = order
        .iter()
        .map(|id| {
            let declaration = declarations.get(id).ok_or("unknown LLBC callee")?;
            let signature: l::Signature =
                serde_json::from_value(declaration.signature.clone()).map_err(|e| e.to_string())?;
            Ok((
                *id,
                CallSignature {
                    function: ids[id],
                    parameters: signature
                        .inputs
                        .iter()
                        .map(|t| records.ty(t.get()))
                        .collect::<Result<_>>()?,
                    result: records.ty(signature.output.get())?,
                },
            ))
        })
        .collect::<Result<BTreeMap<_, _>>>()?;
    let functions = order
        .iter()
        .map(|id| lower_raw(declarations[id], &calls, &records))
        .collect::<Result<Vec<_>>>()?;
    Ok(crate::compilation::Program {
        functions,
        records: records.layouts,
        enums: records.enums.layouts,
    })
}
