//! A private Option loop can borrow its moved Some payload for closed readonly calls.
use super::*;
use crate::scalar_core::{cleanup_free_call, local_place_occurrences, optional_records};

pub(super) fn check(
    body: &l::Block,
    scope: &split::Scope<'_>,
    layouts: &BTreeMap<l::Id, Vec<Shape>>,
    declarations: &BTreeMap<l::Id, &l::Declaration>,
    function: &mut FunctionPlan,
    initialized: &BTreeSet<l::Id>,
) -> Result<bool> {
    let [
        l::Statement {
            kind: l::StatementKind::Switch(switch),
        },
    ] = body.statements.as_slice()
    else {
        return Ok(false);
    };
    let l::Scrutinee::Discriminant(subject) = &switch.data.scrutinee else {
        return Ok(false);
    };
    let (l::PlaceKind::Local(option), l::Type::Adt(adt)) = (&subject.kind, subject.ty.get()) else {
        return Ok(false);
    };
    let Shape::OptionalRecord(record) = scope.shape(subject.ty.get())? else {
        return Ok(false);
    };
    let refuse = || "private owned Option loop requires a scoped readonly Some arm".to_owned();
    if !initialized.contains(option) {
        return Err(refuse());
    }
    let (none, some) = optional_records::optional_arms(switch, adt)?;
    if !matches!(
        switch.branches[none].statements.as_slice(),
        [l::Statement {
            kind: l::StatementKind::Break(0)
        }]
    ) {
        return Err(refuse());
    }
    let binding = optional_records::some_binding(&switch.branches[some], *option, adt)?;
    if initialized.contains(&binding.destination)
        || place(binding.target, scope, layouts)?.shape != Shape::Record(record)
        || scope.shape(binding.payload.ty.get())? != Shape::Record(record)
    {
        return Err(refuse());
    }
    let Some((end, arm)) = binding.rest.split_last() else {
        return Err(refuse());
    };
    if !matches!(end.kind, l::StatementKind::Continue(0)) {
        return Err(refuse());
    }
    let declaration = declarations[&function.declaration];
    let count = declaration.body["Structured"]["bound_body_regions"]
        .as_u64()
        .ok_or_else(refuse)?;
    let payload = binding.destination;
    calls(scope, arm, payload, declaration, count)?;

    let mut inputs = initialized.clone();
    inputs.remove(option);
    inputs.insert(payload);
    let arm = split::Scope {
        statements: arm,
        offset: 0,
        fallthrough: true,
        locals: scope.locals.clone(),
        inputs,
        field_types: scope.field_types,
    };
    let mut branch = FunctionPlan::empty(
        function.declaration,
        function.parameters.clone(),
        function.result.clone(),
    );
    branch.readonly_payloads.insert(payload);
    let exit = inspect(
        &arm,
        layouts,
        declarations,
        &mut branch,
        false,
        &Default::default(),
    )?;
    if !exit.contains(option) || exit.contains(&payload) || !branch.storage_locals.is_empty() {
        return Err(refuse());
    }
    function.readonly_payloads.insert(payload);
    function.callees.extend(branch.callees);
    Ok(true)
}

fn calls(
    scope: &split::Scope<'_>,
    statements: &[l::Statement],
    payload: l::Id,
    declaration: &l::Declaration,
    count: u64,
) -> Result<()> {
    let refuse =
        || "private owned Option payload loan must end at its checked readonly call".to_owned();
    for (position, statement) in statements.iter().enumerate() {
        match &statement.kind {
            l::StatementKind::Assign(target, l::Rvalue::Ref(borrow)) => {
                let l::PlaceKind::Local(local) = target.kind else {
                    return Err(refuse());
                };
                if !matches!(borrow.kind, l::BorrowKind::Shared)
                    || !matches!(borrow.place.kind, l::PlaceKind::Local(id) if id == payload)
                    || local_place_occurrences(&declaration.body, local) != 2
                    || !matches!(position.checked_sub(1).and_then(|index| statements.get(index)),
                        Some(l::Statement {kind: l::StatementKind::StorageLive(id)}) if *id == local)
                    || !matches!(statements.get(position + 2),
                        Some(l::Statement {kind: l::StatementKind::StorageDead(id)}) if *id == local)
                    || !matches!(statements.get(position + 1),
                        Some(l::Statement {kind: l::StatementKind::Call(call)})
                            if matches!(call.call.args.as_slice(), [l::Operand::Move(p)]
                                if matches!(p.kind, l::PlaceKind::Local(id) if id == local)))
                {
                    return Err(refuse());
                }
            }
            l::StatementKind::Call(call) => {
                let l::Function::Regular(reference) = &call.call.func;
                let l::FunctionKind::Fun(callee) = reference.kind;
                if !scope.field_types.readonly_hosts.is_some_and(|leaves| leaves.contains_key(&callee))
                    || reference.generics.get("regions").is_none_or(|regions| {
                        !matches!(regions.as_slice(), [region] if region["Body"].as_u64().is_some_and(|n| n < count))
                    })
                    || !matches!(position.checked_sub(1).and_then(|index| statements.get(index)),
                        Some(l::Statement {kind: l::StatementKind::Assign(_, l::Rvalue::Ref(_))}))
                {
                    return Err(format!("{} (callee {callee})", refuse()));
                }
                cleanup_free_call(call)?;
            }
            l::StatementKind::Assign(destination, _)
                if !matches!(destination.kind,
                l::PlaceKind::Local(id) if id != payload) =>
            {
                return Err(refuse());
            }
            l::StatementKind::StorageLive(id) if *id == payload => return Err(refuse()),
            l::StatementKind::Assign(..)
            | l::StatementKind::StorageLive(_)
            | l::StatementKind::StorageDead(_)
            | l::StatementKind::Borrowck(l::Borrowck::FakeRead(_)) => {}
            _ => return Err(refuse()),
        }
    }
    Ok(())
}
