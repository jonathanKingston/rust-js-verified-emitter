//! Assemble the checked live renderer and its ordinary DOM dependencies.
use super::{Effects, Result, owned_args, reconcile, render_header, render_rows, row_update, view};
use crate::{
    llbc_unit::LoweredLlbc,
    scalar_core::{
        render_header::{
            Header,
            row::{Producers, reconcile::Reconcile},
            tail::Tail,
        },
        vectors::bounded_map::live_view::LiveView,
    },
};
use core_ir as c;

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
    let element = *unit
        .records
        .ids
        .get(&source.header.element)
        .ok_or("renderer missing Element")?;
    let row = *unit
        .records
        .ids
        .get(&source.tail.row)
        .ok_or("renderer missing Task")?;
    let item = c::Type::Record(element);
    let option = c::Type::OptionalRecord(element);
    let finish = unit
        .calls
        .get(&source.tail.finish.declaration)
        .ok_or("renderer missing its original cursor finisher")?;
    if finish.parameters != [option] || finish.result != c::Type::Unit {
        return Err("renderer cursor finisher signature mismatch".into());
    }
    let finish = finish.function;
    // Existing readonly leaves use Core references. The persistent cursor
    // carries Element values, which are allocated only into private readonly
    // slots when a verified ordinary callee expects a reference.
    let mut ordinary = |id, parameters: &[c::Type]| {
        let original = unit
            .calls
            .get(&id)
            .ok_or("renderer missing original checked DOM helper")?;
        let adapter = owned_args::lower(original, parameters)?;
        let assigned = c::FunctionId(unit.functions.len());
        unit.functions.push(adapter);
        Ok::<_, String>(assigned)
    };
    let getter = ordinary(original.item_id.site.declaration, &[item])?;
    let append = ordinary(original.append.site.declaration, &[item; 2])?;
    let insert = ordinary(original.insert_before.site.declaration, &[item; 3])?;
    let next = ordinary(original.skip_next.site.declaration, &[item])?;
    let remove = ordinary(original.remove.site.declaration, &[item])?;
    let child = ordinary(
        source.producers.update.child.declaration,
        &[item, c::Type::Str],
    )?;

    let [view_id, head, rows, reconcile_id, creation, update] =
        [0, 1, 2, 3, 4, 5].map(|offset| c::FunctionId(unit.functions.len() + offset));
    let [create_body, update_body] =
        row_update::lower_producers(source.producers, source.tail, child, creation, update, unit)?;
    let view_layout = view::Layout::from_source(source.view, &unit.records)?;
    let row_layout =
        render_rows::Layout::from_source(source.header, source.tail, editing, &unit.records)?;
    let abi = unit
        .targets
        .external
        .as_mut()
        .ok_or("renderer requires an enclosing external root")?;
    let mut effects = Effects {
        function: view_id,
        capabilities: &mut unit.capabilities,
        abi,
    };
    let view_body = view::lower(&view_layout, editing, head, &mut effects)?;
    effects.function = head;
    let head_body = render_header::lower(
        source.header,
        view_layout.continuation_parameters(editing),
        rows,
        &unit.calls,
        &unit.records,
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
    unit.functions.extend([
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
mod tests;
