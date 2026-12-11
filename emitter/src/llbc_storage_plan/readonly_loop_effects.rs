//! Companion record loans for a checked private vector observation loop.
use super::*;
use crate::scalar_core::vectors::private_observation::Witness;

pub(super) struct Effects {
    pub(super) statements: BTreeSet<usize>,
    pub(super) locals: BTreeSet<l::Id>,
    pub(super) storage: BTreeSet<l::Id>,
    pub(super) callee: l::Id,
}

pub(super) fn check(
    scope: &split::Scope<'_>,
    layout: &BTreeMap<l::Id, Vec<Shape>>,
    declarations: &BTreeMap<l::Id, &l::Declaration>,
    body: &l::Block,
    initialized: &BTreeSet<l::Id>,
    witness: &Witness<'_>,
) -> Result<Effects> {
    let refuse =
        || "private vector loop has an unchecked readonly call or companion loan".to_owned();
    if !initialized.contains(&witness.field.owner)
        || scope.locals.get(&witness.field.owner) != Some(&Shape::Record(witness.owner_type))
    {
        return Err("private Vec loop requires a live owned record at loop entry".into());
    }
    let position = witness.consumer.call.position;
    let Some(l::StatementKind::Call(call)) = body.statements.get(position).map(|s| &s.kind) else {
        return Err(refuse());
    };
    let declaration = declarations
        .get(&witness.consumer.callee)
        .ok_or_else(refuse)?;
    let (inputs, result) = signature_with(declaration, scope.field_types)?;
    let output = place(&call.dest, scope, layout)?;
    if call.call.args.len() != inputs.len()
        || output.dereference
        || !output.fields.is_empty()
        || output.shape != result
        || initialized.contains(&output.local)
        || !matches!(
            result,
            Shape::Unit | Shape::Bool | Shape::U32 | Shape::OptionalU32 | Shape::OptionalRecord(_)
        )
    {
        return Err(refuse());
    }

    let mut effects = Effects {
        statements: [
            witness.length_capture.position,
            witness.length.position,
            witness.index_capture.position,
            witness.index.position,
            witness.element_view.position,
            witness.argument_view.position,
            position,
        ]
        .into(),
        locals: witness
            .vector_loans
            .into_iter()
            .chain(witness.element_values)
            .chain([witness.forwarded, output.local])
            .collect(),
        storage: BTreeSet::from([witness.field.owner]),
        callee: witness.consumer.callee,
    };
    for (index, (argument, input)) in call.call.args.iter().zip(inputs).enumerate() {
        if index == witness.consumer.argument {
            if !matches!(input, Shape::Reference { access: Access::Shared, record, .. }
                if record == witness.consumer.element)
            {
                return Err(refuse());
            }
            continue;
        }
        if let Shape::Reference {
            record,
            access: Access::Shared,
            ..
        } = input
        {
            let l::Operand::Move(argument) = argument else {
                return Err(refuse());
            };
            let l::PlaceKind::Local(leaf) = argument.kind else {
                return Err(refuse());
            };
            let (leaf_site, leaf_borrow) = single_borrow(body, position, leaf)?;
            let l::PlaceKind::Projection(base, l::Projection::Deref) = &leaf_borrow.place.kind
            else {
                return Err(refuse());
            };
            let l::PlaceKind::Local(parent) = base.kind else {
                return Err(refuse());
            };
            let (parent_site, parent_borrow) = single_borrow(body, leaf_site, parent)?;
            let origin = place(&parent_borrow.place, scope, layout)?;
            if !compatible(&place(argument, scope, layout)?.shape, &input)
                || place(&leaf_borrow.place, scope, layout)?.shape != Shape::Record(record)
                || origin.shape != Shape::Record(record)
                || origin.dereference
                || !origin.fields.is_empty()
                || !initialized.contains(&origin.local)
                || origin.local == witness.field.owner
                || [parent, leaf].iter().any(|&local| {
                    initialized.contains(&local)
                        || witness.uses(local) != 2
                        || !one_marker(&body.statements[..parent_site], local, true)
                        || !one_marker(&body.statements[position + 1..], local, false)
                })
                || !effects.locals.insert(parent)
                || !effects.locals.insert(leaf)
            {
                return Err(refuse());
            }
            effects.statements.extend([parent_site, leaf_site]);
            effects.storage.insert(origin.local);
        } else if !matches!(
            input,
            Shape::Unit
                | Shape::Bool
                | Shape::U32
                | Shape::Usize
                | Shape::OptionalU32
                | Shape::OptionalRecord(_)
        ) {
            return Err(refuse());
        }
    }
    Ok(effects)
}

fn one_marker(statements: &[l::Statement], local: l::Id, live: bool) -> bool {
    statements
        .iter()
        .filter(|statement| {
            if live {
                matches!(statement.kind, l::StatementKind::StorageLive(id) if id == local)
            } else {
                matches!(statement.kind, l::StatementKind::StorageDead(id) if id == local)
            }
        })
        .count()
        == 1
}

fn single_borrow(body: &l::Block, before: usize, local: l::Id) -> Result<(usize, &l::Borrow)> {
    let mut sites =
        body.statements[..before]
            .iter()
            .enumerate()
            .filter_map(|(position, s)| match &s.kind {
                l::StatementKind::Assign(place, l::Rvalue::Ref(borrow))
                    if matches!(place.kind, l::PlaceKind::Local(id) if id == local)
                        && matches!(borrow.kind, l::BorrowKind::Shared) =>
                {
                    Some((position, borrow))
                }
                _ => None,
            });
    let site = sites
        .next()
        .ok_or("private loop call requires an explicit shared loan")?;
    if sites.next().is_some() {
        return Err("private loop call requires one shared loan per local".into());
    }
    validate_unit_metadata(site.1)?;
    Ok(site)
}
