//! Bind the original first-order title edit to the checked live field store.
use crate::{
    aeneas_apply::CheckedApply,
    aeneas_core::qualified_rust_path,
    aeneas_drain::{
        LayoutTables, SourceFiles,
        layout::{Compare, Shape},
    },
    aeneas_indexed_removal::{Artifacts, CheckedIndexedRemoval},
    compilation::aeneas_live::Registry,
    external_core::{Effects, model_edit},
    llbc as l,
    scalar_core::{
        RecordContext, owned_text,
        owned_text::projected_mut::edits::model_title::{self, Authority, Witness},
        vectors,
    },
};
use core_ir as c;
use serde::Deserialize;
use std::collections::BTreeMap;

const SOURCE: &str = "Aeneas title edit differs from its checked original source and live store";

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Role {
    format: String,
    declaration: String,
    #[serde(rename = "loop")]
    loop_name: String,
    body: String,
    layout: Shape,
    vector_field: usize,
    id_field: usize,
    title_field: usize,
    trim: String,
    is_empty: String,
    from_view: String,
    empty_remove: String,
    cursor_bits: u8,
    index_bits: u8,
    artifacts: Artifacts,
}

fn provenance(files: SourceFiles<'_>) -> crate::aeneas_set_all::SourceFiles<'_> {
    crate::aeneas_set_all::SourceFiles {
        lean: files.lean,
        lean_object: files.lean_object,
        llbc: files.llbc,
    }
}

pub struct CheckedTitleEdit<'a> {
    role: Role,
    original: Witness,
    removal: &'a CheckedIndexedRemoval,
}

pub fn prepare<'a>(
    candidate: &[u8],
    trusted_replay: &[u8],
    files: SourceFiles<'_>,
    removal: &'a CheckedIndexedRemoval,
) -> Result<CheckedTitleEdit<'a>, String> {
    if candidate != trusted_replay {
        return Err(
            "Aeneas title edit requires the exact independently replayed source roles".into(),
        );
    }
    let role: Role = serde_json::from_slice(candidate).map_err(|error| error.to_string())?;
    let original_files = provenance(files);
    let (namespace, _) = role.declaration.split_once('.').ok_or(SOURCE)?;
    let shape = &role.layout;
    let Shape::Record {
        nominal: model,
        fields,
    } = shape
    else {
        return Err(SOURCE.into());
    };
    let Some(Shape::Vector { element }) = fields.get(role.vector_field).map(|field| &field.kind)
    else {
        return Err(SOURCE.into());
    };
    let Shape::Record {
        nominal: row,
        fields,
    } = element.as_ref()
    else {
        return Err(SOURCE.into());
    };
    if role.format != "aeneas-live-title-edit-v1"
        || !role.artifacts.matches(original_files)
        || role.cursor_bits != 32
        || role.index_bits != 64
        || role.loop_name != format!("{}_loop", role.declaration)
        || role.body != format!("{}.body", role.loop_name)
        || role.empty_remove != removal.declaration()
        || role.trim != format!("{namespace}.core.str.Str.trim")
        || role.is_empty != format!("{namespace}.core.str.Str.is_empty")
        || role.from_view
            != format!("{namespace}.alloc.string.String.Insts.CoreConvertFromShared0Str.from")
        || !matches!(
            fields.get(role.id_field).map(|field| &field.kind),
            Some(Shape::U32)
        )
        || !matches!(
            fields.get(role.title_field).map(|field| &field.kind),
            Some(Shape::String)
        )
    {
        return Err(SOURCE.into());
    }
    let change = removal.source_change(original_files)?;
    if change.vector_field != role.vector_field || change.search.field != role.id_field {
        return Err(SOURCE.into());
    }
    let source: l::Source =
        serde_json::from_slice(files.llbc).map_err(|error| error.to_string())?;
    let qualify = |meta: &l::ItemMeta| {
        qualified_rust_path(namespace, &source.translated.crate_name, &meta.name)
    };
    let record = |id| {
        source
            .translated
            .type_decls
            .get(id)
            .and_then(Option::as_ref)
            .filter(|decl: &&l::TypeDeclaration| decl.def_id == id && decl.item_meta.is_local)
            .and_then(|decl| qualify(&decl.item_meta))
    };
    if record(change.model).as_deref() != Some(model) || record(change.task).as_deref() != Some(row)
    {
        return Err(SOURCE.into());
    }
    let function = |name: &str| {
        let mut found = source.translated.fun_decls.iter().flatten().filter(|decl| {
            decl.item_meta.is_local
                && !decl.item_meta.is_extern
                && qualify(&decl.item_meta).as_deref() == Some(name)
        });
        match (found.next(), found.next()) {
            (Some(decl), None) => Ok(decl),
            _ => Err(SOURCE),
        }
    };
    let context = RecordContext {
        shared_profile: Some(c::PointerWidth::Bits64),
        owned_text: owned_text::Intrinsics::identify(&source)?,
        vectors: vectors::Intrinsics::identify(&source)?,
        ..RecordContext::default()
    };
    let original = model_title::check(
        &source,
        &context,
        Authority {
            editor: function(&role.declaration)?,
            remove: function(&role.empty_remove)?,
            model: change.model,
            task: change.task,
            vector_field: role.vector_field,
            id_field: role.id_field,
            title_field: role.title_field,
        },
    )?;
    Ok(CheckedTitleEdit {
        role,
        original,
        removal,
    })
}

impl CheckedTitleEdit<'_> {
    pub(crate) fn declaration(&self) -> &str {
        &self.role.declaration
    }

    /// This edit consumes a previously observed App editing payload through its
    /// established live type. An owned u32 conversion would change JS equality.
    pub fn append_to(
        &self,
        registry: &mut Registry<'_>,
        files: SourceFiles<'_>,
        apply: &CheckedApply,
    ) -> Result<c::FunctionId, String> {
        if !self.role.artifacts.matches(provenance(files)) || !apply.matches_source(files) {
            return Err(SOURCE.into());
        }
        let layout = apply.live_layout(registry)?;
        let layouts = LayoutTables {
            record_ids: registry.record_ids,
            enum_ids: registry.enum_ids,
            records: &registry.program.records,
            enums: &registry.program.enums,
        };
        if !self.role.layout.matches(
            c::Type::Record(layout.model),
            &Compare {
                records: layouts.records,
                enums: layouts.enums,
                nominal: Some(&layouts),
            },
        ) {
            return Err(SOURCE.into());
        }
        let model = &registry.program.records[layout.model.0];
        let Some(c::Type::Vector(c::VectorElement::Record(row))) = model
            .fields
            .get(self.role.vector_field)
            .map(|field| field.ty)
        else {
            return Err(SOURCE.into());
        };
        let records = BTreeMap::from([
            (self.original.model, layout.model),
            (self.original.task, row),
        ]);
        let observed = c::Type::External(c::ExternalType::U32Observation {
            record: layout.app,
            field: layout.editing_field,
        });
        // Build the companion removal in the same ABI table and withdraw both
        // additions on any admission error before the caller can use the edit.
        let first = registry.program.functions.len();
        let first_capability = registry.capabilities.len();
        let previous_abi = registry.targets.external.clone();
        let remove = self.removal.append_for_observed_id(registry, observed)?;
        let function = c::FunctionId(registry.program.functions.len());
        let abi = registry
            .targets
            .external
            .as_mut()
            .expect("observed removal creates the ABI table");
        let body = model_edit::lower(
            &self.original,
            &records,
            (layout.app, layout.editing_field),
            (self.original.remove, remove),
            &mut Effects {
                function,
                capabilities: &mut registry.capabilities,
                abi,
            },
        )
        .inspect_err(|_| {
            registry.program.functions.truncate(first);
            registry.capabilities.truncate(first_capability);
            registry.targets.external = previous_abi;
        })?;
        registry.program.functions.push(body);
        Ok(function)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aeneas_drain::layout::Owned;
    use crate::compilation::Program;

    #[test]
    #[ignore = "requires unchanged TodoMVC and the independently checked title edit, removal and Apply witnesses"]
    fn original_aeneas_title_edit_joins_the_checked_live_store() {
        let read = |name| std::fs::read(std::env::var_os(name).unwrap()).unwrap();
        let (lean, object, llbc, bindings) = (
            read("AENEAS_APPLY_LEAN"),
            read("AENEAS_APPLY_OLEAN"),
            read("LLBC_LIVE_SNAPSHOT_ACTUAL"),
            read("LLBC_APPLY_BINDINGS"),
        );
        let files = SourceFiles {
            lean: &lean,
            lean_object: &object,
            llbc: &llbc,
            bindings: &bindings,
        };
        let replay = read("AENEAS_INDEXED_REMOVAL_WITNESS");
        let removal =
            crate::aeneas_indexed_removal::prepare(&replay, &replay, provenance(files)).unwrap();
        let replay = read("AENEAS_TITLE_EDIT_WITNESS");
        let title = prepare(&replay, &replay, files, &removal).unwrap();
        let mut forged: serde_json::Value = serde_json::from_slice(&replay).unwrap();
        forged["emptyRemove"] = serde_json::json!("TodoMvcModel.todo.toggle");
        let forged = serde_json::to_vec(&forged).unwrap();
        assert!(prepare(&forged, &replay, files, &removal).is_err());
        assert!(prepare(&forged, &forged, files, &removal).is_err());
        let replay = read("AENEAS_LIVE_APPLY_WITNESS");
        let apply = crate::aeneas_apply::prepare(&replay, &replay, files).unwrap();

        let owned = Owned::new(&title.role.layout).unwrap();
        let table = owned.tables();
        let model = table.record_ids["TodoMvcModel.todo.Model"];
        let row = table.record_ids["TodoMvcModel.todo.Task"];
        let mut records = table.records.to_vec();
        let app = c::RecordId(records.len());
        records.push(c::RecordLayout {
            fields: vec![
                c::RecordField {
                    name: "model".into(),
                    ty: c::Type::Record(model),
                },
                c::RecordField {
                    name: "editing".into(),
                    ty: c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
                },
            ],
        });
        let mut ids = table.record_ids.clone();
        ids.insert("TodoMvcModel.App".into(), app);
        let mut registry = Registry {
            program: Program {
                functions: vec![],
                records,
                enums: table.enums.to_vec(),
            },
            profile: c::PointerWidth::Bits64,
            record_ids: &ids,
            enum_ids: table.enum_ids,
            declarations: Default::default(),
            capabilities: vec![],
            targets: Default::default(),
        };
        let mut stale = files;
        stale.bindings = b"not the approved bindings";
        assert!(title.append_to(&mut registry, stale, &apply).is_err());
        assert!(registry.program.functions.is_empty() && registry.targets.external.is_none());
        let edit = title.append_to(&mut registry, files, &apply).unwrap();
        let edited = &registry.program.functions[edit.0];
        assert_eq!(edited.result, c::Type::Bool);
        assert_eq!(
            edited.parameters[1],
            c::Type::External(c::ExternalType::U32Observation {
                record: app,
                field: 1,
            })
        );
        let abi = registry.targets.external.unwrap();
        let edits = edited
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .filter_map(|instruction| match instruction.operation {
                c::Operation::HostCall { capability, .. } => match abi.effect(capability) {
                    Some(c::ExternalEffect::WriteDataField { record, field }) => {
                        Some((record, field))
                    }
                    _ => None,
                },
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(edits, [(row, 2)]);
        let c::Operation::Call {
            function: remove, ..
        } = edited.blocks[1].instructions[0].operation
        else {
            panic!("expected the authenticated empty-title removal call")
        };
        let [literal, _] = registry.program.functions[remove.0].blocks[0]
            .instructions
            .as_slice()
        else {
            panic!("expected the selected removal specialization")
        };
        assert!(matches!(
            literal.operation,
            c::Operation::Literal(c::Value::Bool(true))
        ));
        assert!(abi.roots.is_empty() && registry.declarations.is_empty());
    }
}
