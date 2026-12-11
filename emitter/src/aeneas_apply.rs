//! Join the checked functional Apply caller to the shared live Core schedule.
use crate::{
    aeneas_core::qualified_rust_path,
    aeneas_drain::SourceFiles,
    aeneas_restore_prefix::Artifacts,
    compilation::aeneas_live::Registry,
    external_core::{ApplyLayout, Effects, lower_live_apply},
    llbc as l, llbc_host_capabilities,
    scalar_core::{RecordContext, optional_drops, owned_text, vectors},
};
use core_ir as c;
use serde::Deserialize;

const SOURCE: &str = "Aeneas Apply differs from the checked source or live call schedule";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Witness {
    format: String,
    artifacts: Artifacts,
    apply: String,
    snapshot: String,
    render: String,
    app: String,
    model: String,
    write: String,
    key: String,
}

pub struct CheckedApply {
    app: String,
    model: String,
    model_field: usize,
    editing_field: usize,
}

/// The replay comes from checking the original functional Apply equation in
/// Lean. The original LLBC separately establishes observable projection order.
pub fn prepare(
    witness: &[u8],
    trusted_replay: &[u8],
    files: SourceFiles<'_>,
) -> Result<CheckedApply, String> {
    if witness != trusted_replay {
        return Err("Aeneas Apply requires exact independently replayed source evidence".into());
    }
    let witness: Witness = serde_json::from_slice(witness).map_err(|error| error.to_string())?;
    if witness.format != "aeneas-live-apply-v1" || !witness.artifacts.matches(files) {
        return Err(SOURCE.into());
    }
    let source: l::Source =
        serde_json::from_slice(files.llbc).map_err(|error| error.to_string())?;
    if source.has_errors
        || source.charon_version != "0.1.336"
        || source.translated.preset != "Aeneas"
        || source.translated.pointer_width()? != c::PointerWidth::Bits64
    {
        return Err(SOURCE.into());
    }
    let (namespace, _) = witness.apply.split_once('.').ok_or(SOURCE)?;
    let qualified = |meta: &l::ItemMeta| {
        qualified_rust_path(namespace, &source.translated.crate_name, &meta.name)
    };
    let declaration = |name: &str| {
        let mut matches = source.translated.fun_decls.iter().flatten().filter(|decl| {
            decl.item_meta.is_local && qualified(&decl.item_meta).as_deref() == Some(name)
        });
        match (matches.next(), matches.next()) {
            (Some(decl), None) => Ok(decl),
            _ => Err(SOURCE),
        }
    };
    let apply = declaration(&witness.apply)?;
    let snapshot = declaration(&witness.snapshot)?;
    let render = declaration(&witness.render)?;
    let write = declaration(&witness.write)?;
    let approved = llbc_host_capabilities::resolve(&source, files.bindings)?;
    let write = approved
        .iter()
        .find(|host| host.declaration == write.def_id)
        .ok_or(SOURCE)?;
    let option = l::option_schema::identify(&source)?;
    let records = RecordContext {
        option_declaration: source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|decl| Some(decl.def_id) == option),
        option_drops: optional_drops::Intrinsics::identify(&source, option)?,
        vectors: vectors::Intrinsics::identify(&source)?,
        owned_text: owned_text::Intrinsics::identify(&source)?,
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|decl| (decl.def_id, decl))
            .collect(),
        ..RecordContext::default()
    };
    let sites = llbc_host_capabilities::apply::check(
        &source,
        apply.def_id,
        render.def_id,
        write,
        &records,
    )?;
    if sites.write.producer != snapshot.def_id
        || sites.key != witness.key
        || sites.save_model.field != sites.render_model.field
    {
        return Err(SOURCE.into());
    }
    let signature: l::Signature =
        serde_json::from_value(apply.signature.clone()).map_err(|error| error.to_string())?;
    let Some(l::Type::Ref(_, referent, _)) = signature.inputs.first().map(l::Untagged::get) else {
        return Err(SOURCE.into());
    };
    let l::Type::Adt(app) = referent.get() else {
        return Err(SOURCE.into());
    };
    let record = |id| {
        source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|decl| decl.def_id == id)
            .ok_or(SOURCE)
    };
    let app = record(app.id)?;
    let l::RecordKind::Struct(fields) =
        serde_json::from_value(app.kind.clone()).map_err(|error| error.to_string())?;
    let Some(l::Type::Adt(model)) = fields
        .get(sites.render_model.field)
        .map(|field| field.ty.get())
    else {
        return Err(SOURCE.into());
    };
    if qualified(&app.item_meta).as_deref() != Some(witness.app.as_str())
        || qualified(&record(model.id)?.item_meta).as_deref() != Some(witness.model.as_str())
    {
        return Err(SOURCE.into());
    }
    Ok(CheckedApply {
        app: witness.app,
        model: witness.model,
        model_field: sites.render_model.field,
        editing_field: sites.render_editing.field,
    })
}

impl CheckedApply {
    /// The compiler caller supplies the independently checked live save and
    /// renderer bodies, including the storage key and authorized hosts. The
    /// owned Aeneas versions cannot satisfy these external signatures.
    /// The resulting private function has no source declaration or export.
    pub fn append_to(
        &self,
        registry: &mut Registry<'_>,
        save: c::FunctionId,
        render: c::FunctionId,
    ) -> Result<c::FunctionId, String> {
        if registry.profile != c::PointerWidth::Bits64 || save == render {
            return Err(SOURCE.into());
        }
        let record = |nominal: &str| {
            let id = *registry.record_ids.get(nominal).ok_or(SOURCE)?;
            if registry
                .record_ids
                .values()
                .filter(|other| **other == id)
                .count()
                != 1
            {
                return Err(SOURCE);
            }
            Ok(id)
        };
        let layout = ApplyLayout {
            app: record(&self.app)?,
            model: record(&self.model)?,
            model_field: self.model_field,
            editing_field: self.editing_field,
        };
        let app = registry.program.records.get(layout.app.0).ok_or(SOURCE)?;
        if app.fields.get(layout.model_field).map(|field| field.ty)
            != Some(c::Type::Record(layout.model))
            || app.fields.get(layout.editing_field).map(|field| field.ty)
                != Some(c::Type::OptionalU32)
        {
            return Err(SOURCE.into());
        }
        let has_signature = |id: c::FunctionId, inputs: &[c::Type]| {
            registry
                .program
                .functions
                .get(id.0)
                .is_some_and(|body| body.parameters == inputs && body.result == c::Type::Unit)
        };
        if !has_signature(save, &[layout.model_type()])
            || !has_signature(render, &[layout.model_type(), layout.editing_type()])
        {
            return Err("Aeneas Apply requires checked live save and renderer signatures".into());
        }
        let id = c::FunctionId(registry.program.functions.len());
        let abi = registry
            .targets
            .external
            .get_or_insert_with(|| c::ExternalAbi {
                roots: vec![],
                capabilities: vec![],
            });
        let body = lower_live_apply(
            &layout,
            save,
            render,
            &mut Effects {
                function: id,
                capabilities: &mut registry.capabilities,
                abi,
            },
        );
        registry.program.functions.push(body);
        Ok(id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compilation::{HostTargets, Program};

    #[test]
    #[ignore = "requires unchanged TodoMVC source, bindings and independently checked Lean replay"]
    fn unchanged_apply_joins_only_checked_live_signatures() {
        let read = |name| std::fs::read(std::env::var_os(name).unwrap()).unwrap();
        let (lean, object, llbc, bindings, replay) = (
            read("AENEAS_APPLY_LEAN"),
            read("AENEAS_APPLY_OLEAN"),
            read("LLBC_LIVE_SNAPSHOT_ACTUAL"),
            read("LLBC_APPLY_BINDINGS"),
            read("AENEAS_LIVE_APPLY_WITNESS"),
        );
        let files = SourceFiles {
            lean: &lean,
            lean_object: &object,
            llbc: &llbc,
            bindings: &bindings,
        };
        let apply = prepare(&replay, &replay, files).unwrap();
        let mut wrong: serde_json::Value = serde_json::from_slice(&replay).unwrap();
        wrong["snapshot"] = wrong["render"].clone();
        let wrong = serde_json::to_vec(&wrong).unwrap();
        assert!(prepare(&wrong, &replay, files).is_err());
        assert!(
            prepare(&wrong, &wrong, files)
                .err()
                .is_some_and(|error| error == SOURCE)
        );

        let app = c::RecordId(0);
        let model = c::RecordId(1);
        let layout = ApplyLayout {
            app,
            model,
            model_field: apply.model_field,
            editing_field: apply.editing_field,
        };
        let records = std::collections::BTreeMap::from([
            (apply.app.clone(), app),
            (apply.model.clone(), model),
        ]);
        let stub = |parameters| c::Function {
            parameters,
            result: c::Type::Unit,
            blocks: vec![],
        };
        let mut registry = Registry {
            program: Program {
                functions: vec![
                    stub(vec![c::Type::Record(model)]),
                    stub(vec![layout.model_type(), layout.editing_type()]),
                ],
                records: vec![
                    c::RecordLayout {
                        fields: vec![
                            c::RecordField {
                                name: "model".into(),
                                ty: c::Type::Record(model),
                            },
                            c::RecordField {
                                name: "editing".into(),
                                ty: c::Type::OptionalU32,
                            },
                        ],
                    },
                    c::RecordLayout { fields: vec![] },
                ],
                enums: vec![],
            },
            profile: c::PointerWidth::Bits64,
            declarations: Default::default(),
            record_ids: &records,
            enum_ids: &Default::default(),
            capabilities: vec![],
            targets: HostTargets::default(),
        };
        let save = c::FunctionId(0);
        let render = c::FunctionId(1);
        assert!(apply.append_to(&mut registry, save, render).is_err());
        assert_eq!(registry.program.functions.len(), 2);
        assert!(registry.targets.external.is_none() && registry.capabilities.is_empty());
        registry.program.functions[save.0] = stub(vec![layout.model_type()]);
        let private = apply.append_to(&mut registry, save, render).unwrap();
        assert_eq!(private, c::FunctionId(2));
        assert_eq!(
            registry.program.functions[private.0].parameters,
            [layout.app_type(), c::Type::Bool]
        );
        assert_eq!(registry.capabilities.len(), 2);
        assert!(
            registry.declarations.is_empty() && registry.targets.external.unwrap().roots.is_empty()
        );
    }
}
