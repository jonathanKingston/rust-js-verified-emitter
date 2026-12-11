//! Source eligibility for a private readonly Option of a scalar handle.
//! The storage frame checks loans and closed calls. Only the witnessed
//! straight-line Boolean presence branch may omit its Some payload.
use super::{Result, l, optional_arms, some_binding};
use crate::scalar_core::{
    RecordContext, local_place_occurrences, promoted_str,
    readonly_host_leaf::{Input, Output},
};
use serde_json::Value;
use std::collections::BTreeSet;

pub(crate) struct Observer<'body> {
    pub(crate) ignored_payload: Option<&'body l::Switch>,
}

pub(crate) fn check<'body>(
    body: &'body l::StructuredBody,
    raw: &Value,
    records: &RecordContext<'_>,
) -> Result<Option<Observer<'body>>> {
    let statements = &body.body.statements;
    let Some((prefix, dispatch, suffix)) = statements
        .iter()
        .position(|s| matches!(s.kind, l::StatementKind::Switch(_)))
        .map(|position| {
            (
                &statements[..position],
                &statements[position],
                &statements[position + 1..],
            )
        })
    else {
        return Ok(None);
    };
    let l::StatementKind::Switch(switch) = &dispatch.kind else {
        unreachable!()
    };
    let l::Scrutinee::Discriminant(subject) = &switch.data.scrutinee else {
        return Ok(None);
    };
    let (l::PlaceKind::Local(option), l::Type::Adt(adt)) = (&subject.kind, subject.ty.get()) else {
        return Ok(None);
    };
    if *option <= body.locals.arg_count || !records.is_optional(adt) {
        return Ok(None);
    }
    let Some(payload) = records.optional_payload(adt)? else {
        return Ok(None);
    };
    let l::Type::Adt(element) = payload.get() else {
        return Ok(None);
    };
    if !prefix.iter().all(|s| {
        matches!(
            s.kind,
            l::StatementKind::StorageLive(_)
                | l::StatementKind::StorageDead(_)
                | l::StatementKind::Assign(_, l::Rvalue::Ref(_))
                | l::StatementKind::Call(_)
        )
    }) {
        return Ok(None);
    }
    let mut calls = prefix.iter().filter_map(|s| match &s.kind {
        l::StatementKind::Call(call) => Some(call),
        _ => None,
    });
    let Some(call) = calls.next() else {
        return Ok(None);
    };
    let Some(producer) = records.readonly_host_leaves.get(&target(call)) else {
        return Ok(None);
    };
    if calls.next().is_some()
        || !matches!(producer.result, Output::OptionalRecord { record, .. } if record == element.id)
        || !matches!(
            producer.arguments.as_slice(),
            [Input::ReceiverField(_), Input::Argument(1)]
        )
        || !matches!(&call.dest.kind, l::PlaceKind::Local(local) if local == option)
        || !matches!(call.dest.ty.get(), l::Type::Adt(output) if output == adt)
        || !matches!(call.call.args.as_slice(), [l::Operand::Move(owner), l::Operand::Move(text)]
            if matches!(owner.ty.get(), l::Type::Ref(_, inner, l::Mutability::Shared)
                if matches!(inner.get(), l::Type::Adt(record) if record.id == producer.receiver))
                && promoted_str::shared_ref(text.ty.get()))
    {
        return Ok(None);
    }
    let (none, some) = optional_arms(switch, adt)?;
    if !switch.branches[none].statements.is_empty() {
        return Ok(None);
    }
    let body_some = &switch.branches[some];
    if let Ok(binding) = some_binding(body_some, *option, adt) {
        if !matches!(binding.payload.ty.get(), l::Type::Adt(found) if found == element)
            || !checked_handle_read(binding.rest, binding.destination, element.id, records)
            || !returns_empty_id(suffix, records)?
        {
            return Ok(None);
        }
        return Ok(Some(Observer {
            ignored_payload: None,
        }));
    }

    // Both edges end the same source scopes. The Some arm never reads the
    // payload and has no call, mutation or destructor to erase.
    let yes = boolean_return(&body_some.statements, true);
    let no = boolean_return(suffix, false);
    let argument_ends: Vec<_> = (1..=body.locals.arg_count).rev().collect();
    if local_place_occurrences(raw, *option) == 2
        && matches!((yes, no), (Some(yes), Some(no))
            if yes == no && yes.contains(option) && yes.ends_with(&argument_ends))
    {
        return Ok(Some(Observer {
            ignored_payload: Some(switch),
        }));
    }
    Ok(None)
}

fn target(call: &l::CallStatement) -> l::Id {
    let l::Function::Regular(reference) = &call.call.func;
    let l::FunctionKind::Fun(id) = reference.kind;
    id
}

fn returns_empty_id(statements: &[l::Statement], records: &RecordContext<'_>) -> Result<bool> {
    let [
        l::Statement {
            kind:
                l::StatementKind::Assign(
                    destination,
                    l::Rvalue::Aggregate(
                        l::Aggregate::Adt(
                            constructed,
                            Some(crate::option_bindings::NONE_TAG),
                            None,
                        ),
                        operands,
                    ),
                ),
        },
        endings @ ..,
        l::Statement {
            kind: l::StatementKind::Return,
        },
    ] = statements
    else {
        return Ok(false);
    };
    let payload = records.optional_payload(constructed)?;
    Ok(matches!(destination.kind, l::PlaceKind::Local(0))
        && matches!(destination.ty.get(), l::Type::Adt(expected) if constructed == expected)
        && payload.as_ref().is_some_and(|ty| {
            crate::scalar_core::ty(ty.get()) == Ok(core_ir::Type::UInt(core_ir::UInt::U32))
        })
        && operands.is_empty()
        && endings
            .iter()
            .all(|statement| matches!(statement.kind, l::StatementKind::StorageDead(_))))
}

fn boolean_return(statements: &[l::Statement], truth: bool) -> Option<Vec<l::Id>> {
    let (last, statements) = statements.split_last()?;
    let (first, endings) = statements.split_first()?;
    let l::StatementKind::Assign(destination, l::Rvalue::Use(l::Operand::Const(value), mode)) =
        &first.kind
    else {
        return None;
    };
    if !matches!(last.kind, l::StatementKind::Return)
        || !matches!(destination.kind, l::PlaceKind::Local(0))
        || !matches!(destination.ty.get(), l::Type::Scalar(l::Scalar::Bool))
        || !matches!(value.get().ty.get(), l::Type::Scalar(l::Scalar::Bool))
        || !matches!(value.get().kind, l::ConstantKind::Bool(value) if value == truth)
        || mode != "Yes"
    {
        return None;
    }
    let ends = endings
        .iter()
        .map(|s| match s.kind {
            l::StatementKind::StorageDead(id) => Some(id),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    (ends.iter().copied().collect::<BTreeSet<_>>().len() == ends.len()).then_some(ends)
}

fn checked_handle_read(
    statements: &[l::Statement],
    payload: l::Id,
    record: l::Id,
    records: &RecordContext<'_>,
) -> bool {
    let mut calls = statements
        .iter()
        .enumerate()
        .filter_map(|(pos, s)| match &s.kind {
            l::StatementKind::Call(call) => Some((pos, call)),
            _ => None,
        });
    let Some((pos, call)) = calls.next() else {
        return false;
    };
    let Some(leaf) = records.readonly_host_leaves.get(&target(call)) else {
        return false;
    };
    if calls.next().is_some()
        || leaf.receiver != record
        || leaf.result != Output::ScalarU32
        || !matches!(leaf.arguments.as_slice(), [Input::ReceiverField(_)])
    {
        return false;
    }
    let Some(l::Statement {
        kind: l::StatementKind::Assign(loan, l::Rvalue::Ref(borrow)),
    }) = pos
        .checked_sub(1)
        .and_then(|previous| statements.get(previous))
    else {
        return false;
    };
    matches!(borrow.kind, l::BorrowKind::Shared)
        && matches!(borrow.place.kind, l::PlaceKind::Local(local) if local==payload)
        && matches!(call.call.args.as_slice(), [l::Operand::Move(place)]
            if matches!((&place.kind,&loan.kind), (l::PlaceKind::Local(argument),l::PlaceKind::Local(local)) if local==argument))
}
