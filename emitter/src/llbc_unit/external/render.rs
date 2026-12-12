//! Assemble the checked live renderer and its ordinary DOM dependencies.
use super::{Effects, Result, owned_args, reconcile, render_header, render_rows, row_update, view};
use crate::{
    llbc as l,
    llbc_unit::LoweredLlbc,
    scalar_core::{
        CallSignature, RecordContext,
        render_header::{
            Header,
            row::{Producers, reconcile::Reconcile},
            tail::Tail,
        },
        vectors::bounded_map::live_view::LiveView,
    },
};
use core_ir as c;
use std::collections::BTreeMap;

pub(crate) mod aeneas;
use super::revised_renderer as revised;

pub(super) struct Witness<'s> {
    pub(super) view: LiveView<'s>,
    pub(super) header: Header<'s>,
    pub(super) tail: Tail,
    pub(super) rows: Producers<'s>,
    pub(super) reconcile: Reconcile,
}

pub(super) struct Target<'a, 's> {
    pub(super) records: &'a RecordContext<'s>,
    pub(super) calls: &'a BTreeMap<l::Id, CallSignature>,
    pub(super) functions: &'a mut Vec<c::Function>,
    pub(super) capabilities: &'a mut Vec<c::HostCapability>,
    pub(super) abi: &'a mut c::ExternalAbi,
}

pub(super) struct Source<'a, 's> {
    pub(super) view: &'a LiveView<'s>,
    pub(super) header: &'a Header<'s>,
    pub(super) tail: &'a Tail,
    pub(super) producers: &'a Producers<'s>,
    pub(super) reconcile: &'a Reconcile,
}

pub(super) fn append(
    source: Source<'_, '_>,
    editing: c::Type,
    unit: &mut LoweredLlbc<'_>,
) -> Result<c::FunctionId> {
    let abi = unit
        .targets
        .external
        .as_mut()
        .ok_or("renderer requires an enclosing external root")?;
    lower(
        source,
        editing,
        Target {
            records: &unit.records,
            calls: &unit.calls,
            functions: &mut unit.functions,
            capabilities: &mut unit.capabilities,
            abi,
        },
    )
}

pub(super) fn lower(
    source: Source<'_, '_>,
    editing: c::Type,
    target: Target<'_, '_>,
) -> Result<c::FunctionId> {
    lower_with_results(source, editing, target, None)
}

pub(super) fn lower_with_results(
    source: Source<'_, '_>,
    editing: c::Type,
    target: Target<'_, '_>,
    checked: Option<revised::Abi>,
) -> Result<c::FunctionId> {
    if source.producers.update.scroll.is_some() != checked.is_some() {
        return Err("renderer requires the matching DOM result schedule".into());
    }
    let Target {
        records,
        calls,
        functions,
        capabilities,
        abi,
    } = target;
    let original = source.reconcile;
    if source.tail.reconcile.declaration != original.declaration
        || source.tail.row != original.task
        || source.tail.id_field != original.id_field
        || source.header.element != original.element
        || original.skip_next.site.declaration != original.same_next.site.declaration
    {
        return Err(
            "renderer needs the exact checked reconciliation body and shared sibling helper".into(),
        );
    }
    let element = *records
        .ids
        .get(&source.header.element)
        .ok_or("renderer missing Element")?;
    let row = *records
        .ids
        .get(&source.tail.row)
        .ok_or("renderer missing Task")?;
    let item = c::Type::Record(element);
    let option = c::Type::OptionalRecord(element);
    let finish = calls
        .get(&source.tail.finish.declaration)
        .ok_or("renderer missing its original cursor finisher")?;
    if finish.parameters != [option] || finish.result != c::Type::Unit {
        return Err("renderer cursor finisher signature mismatch".into());
    }
    let finish = finish.function;
    // Existing readonly leaves use Core references. The persistent cursor
    // carries Element values, which are allocated only into private readonly
    // slots when a verified ordinary callee expects a reference.
    let mut ordinary = |id, parameters: &[c::Type], consumer: Option<revised::Abi>| {
        let original = calls
            .get(&id)
            .ok_or("renderer missing original checked DOM helper")?;
        let mut adapter = owned_args::lower(original, parameters)?;
        if let Some(contract) = consumer {
            contract.consume(&mut adapter)?;
        }
        let assigned = c::FunctionId(functions.len());
        functions.push(adapter);
        Ok::<_, String>(assigned)
    };
    let getter = ordinary(original.item_id.site.declaration, &[item], None)?;
    let append = ordinary(original.append.site.declaration, &[item; 2], checked)?;
    let insert = ordinary(original.insert_before.site.declaration, &[item; 3], checked)?;
    let next = ordinary(original.skip_next.site.declaration, &[item], None)?;
    let remove = ordinary(original.remove.site.declaration, &[item], None)?;
    let child = match checked {
        Some(contract) => contract.child,
        None => ordinary(
            source.producers.update.child.declaration,
            &[item, c::Type::Str],
            None,
        )?,
    };

    let [view_id, head, rows, reconcile_id, creation, update] =
        [0, 1, 2, 3, 4, 5].map(|offset| c::FunctionId(functions.len() + offset));
    let mut effects = Effects {
        function: creation,
        capabilities,
        abi,
    };
    let [create_body, update_body] = row_update::lower_producers(
        source.producers,
        source.tail,
        child,
        checked,
        update,
        records,
        &mut effects,
    )?;
    let view_layout = view::Layout::from_source(source.view, records)?;
    let row_layout =
        render_rows::Layout::from_source(source.header, source.tail, editing, records)?;
    effects.function = view_id;
    let view_body = view::lower(&view_layout, editing, head, &mut effects)?;
    effects.function = head;
    let head_body = render_header::lower_with_results(
        source.header,
        view_layout.continuation_parameters(editing),
        rows,
        checked,
        calls,
        records,
        &mut effects,
    )?;
    effects.function = rows;
    let rows_body = render_rows::lower(row_layout, reconcile_id, finish, &mut effects);
    effects.function = reconcile_id;
    let reconcile_body = reconcile::lower(
        reconcile::Layout {
            element,
            row,
            id: source.tail.id_field,
        },
        reconcile::Calls {
            new_row: creation,
            update,
            item_id: getter,
            append,
            insert_before: insert,
            next,
            remove,
        },
        &mut effects,
    );
    functions.extend([
        view_body,
        head_body,
        rows_body,
        reconcile_body,
        create_body,
        update_body,
    ]);
    Ok(view_id)
}

#[cfg(test)]
pub(super) mod tests;
