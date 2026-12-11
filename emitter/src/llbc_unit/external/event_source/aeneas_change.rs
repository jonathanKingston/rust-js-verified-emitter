//! Assemble the original Change schedule over certified Aeneas callees.
use super::{GRAPH, Graph, Result, check};
use crate::{
    aeneas_change_set_all::{CheckedChangeSetAll, helpers::BoundHelpers},
    aeneas_core::qualified_rust_path,
    aeneas_drain::{LayoutTables, SourceFiles},
    compilation::aeneas_live::Registry,
    external_core::{Effects, U32},
    llbc as l, llbc_host_capabilities,
    llbc_unit::external::{change_click, indexed_removal},
};
use core_ir as c;
use std::collections::BTreeMap;

pub(crate) fn append_change(
    checked: &CheckedChangeSetAll<'_>,
    files: SourceFiles<'_>,
    helpers: BoundHelpers,
    apply: c::FunctionId,
    registry: &mut Registry<'_>,
) -> Result<c::FunctionId> {
    let (root, _, site) = checked.apply_site(files)?;
    let lsource: l::Source =
        serde_json::from_slice(files.llbc).map_err(|error| error.to_string())?;
    let approved = llbc_host_capabilities::resolve(&lsource, files.bindings)?;
    let context = crate::llbc_unit::source_records(&lsource, registry.profile, &approved, true)?;
    let graph = Graph::new(&lsource)?;
    let original_root = checked.dispatch_source(files)?;
    let source = check(&lsource, graph.get(original_root)?, &context, &approved)?;
    let mutation = &source.arms.mutations;
    if source.arms.change.declaration != site.caller
        || source.arms.change.tag != checked.arm().tag
        || source.apply_declaration != site.apply
        || source.arms.helpers.closest != site.closest
        || mutation.set_all_declaration != site.mutation
        || mutation.set_all.model != site.model
    {
        return Err(GRAPH.into());
    }
    let namespace = root.split_once('.').ok_or(GRAPH)?.0;
    let nominal_ids = lsource
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter_map(|decl| {
            let name = qualified_rust_path(
                namespace,
                &lsource.translated.crate_name,
                &decl.item_meta.name,
            )?;
            Some((decl.def_id, *registry.record_ids.get(&name)?))
        })
        .collect::<BTreeMap<_, _>>();
    let model = *nominal_ids.get(&site.model).ok_or(GRAPH)?;
    let app = *nominal_ids.get(&site.app).ok_or(GRAPH)?;
    let event = c::Type::Record(*nominal_ids.get(&site.event).ok_or(GRAPH)?);
    let element = *nominal_ids.get(&site.element).ok_or(GRAPH)?;
    let sig = |id: c::FunctionId, input: &[c::Type], result| {
        registry
            .program
            .functions
            .get(id.0)
            .is_some_and(|body| body.parameters == input && body.result == result)
    };
    let app_ro = c::Type::External(c::ExternalType::Record {
        record: app,
        access: c::RecordAccess::ReadOnly,
    });
    if !sig(helpers.matches, &[event, c::Type::Str], c::Type::Bool)
        || !sig(
            helpers.target,
            &[event],
            c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
        )
        || !sig(
            helpers.closest,
            &[event, c::Type::Str],
            c::Type::OptionalRecord(element),
        )
        || !sig(helpers.event, &[U32], event)
        || !sig(apply, &[app_ro, c::Type::Bool], c::Type::Unit)
    {
        return Err(GRAPH.into());
    }
    let mut abi = registry.targets.external.clone().ok_or(GRAPH)?;
    let start = registry.program.functions.len();
    let by_id = c::FunctionId(start);
    let toggle = c::FunctionId(start + 1);
    let set_all = c::FunctionId(start + 2);
    let arm = c::FunctionId(start + 3);
    let mut effects = Effects {
        function: by_id,
        capabilities: &mut registry.capabilities,
        abi: &mut abi,
    };
    let by_id_body =
        indexed_removal::lower_change(&mutation.id_change, &nominal_ids, U32, &mut effects)?;
    let toggle_body = indexed_removal::lower_wrapper(&mutation.toggle, model, by_id, U32);
    let set_all_body = checked.mutation().lower(
        &LayoutTables {
            record_ids: registry.record_ids,
            enum_ids: registry.enum_ids,
            records: &registry.program.records,
            enums: &registry.program.enums,
        },
        set_all,
        &mut registry.capabilities,
        &mut abi,
    )?;
    let private = BTreeMap::from([
        (source.arms.helpers.closest, helpers.closest),
        (source.arms.helpers.matches, helpers.matches),
        (source.arms.helpers.target_id, helpers.target),
        (mutation.toggle.function, toggle),
        (mutation.set_all_declaration, set_all),
        (source.apply_declaration, apply),
    ]);
    let ordinary = BTreeMap::from([(site.checked_host, helpers.checked)]);
    let arm_body = change_click::lower(
        &source.arms.change.checked,
        &nominal_ids,
        &ordinary,
        &private,
        &mut Effects {
            function: arm,
            capabilities: &mut registry.capabilities,
            abi: &mut abi,
        },
    )?;
    registry
        .program
        .functions
        .extend([by_id_body, toggle_body, set_all_body, arm_body]);
    registry.targets.external = Some(abi);
    Ok(arm)
}
