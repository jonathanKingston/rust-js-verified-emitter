//! Source witness for handing a prepared enum into an inherited mutable
//! record loan after verified hosted text. Storage never sees the text owners.
use super::*;
use crate::scalar_core::{RecordContext, local_place_occurrences, owned_text, vectors};
use std::ops::Range;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct HostedTextSuffix {
    pub(super) start: usize,
    pub(super) loan: usize,
    pub(super) enum_live: usize,
    pub(super) enum_copy: usize,
    pub(super) call: usize,
    pub(super) enum_value: l::Id,
    pub(super) ignored: BTreeSet<usize>,
}

fn direct(place: &l::Place) -> Option<l::Id> {
    match place.kind {
        l::PlaceKind::Local(local) => Some(local),
        _ => None,
    }
}

fn loan_owner(borrow: &l::Borrow, arity: usize) -> Option<l::Id> {
    let l::PlaceKind::Projection(base, l::Projection::Deref) = &borrow.place.kind else {
        return None;
    };
    if !matches!(base.ty.get(), l::Type::Ref(_, _, l::Mutability::Mut)) {
        return None;
    }
    direct(base).filter(|id| (1..=arity).contains(id))
}

impl HostedTextSuffix {
    pub(super) fn find(
        source: &l::Source,
        raw: &Value,
        body: &l::StructuredBody,
        records: &RecordContext<'_>,
    ) -> Result<Option<Self>> {
        let statements = &body.body.statements;
        let Some((loan_at, owner, destination)) =
            statements.iter().enumerate().find_map(|(at, statement)| {
                let l::StatementKind::Assign(dest, l::Rvalue::Ref(borrow)) = &statement.kind else {
                    return None;
                };
                matches!(borrow.kind, l::BorrowKind::TwoPhaseMut)
                    .then(|| {
                        Some((
                            at,
                            loan_owner(borrow, body.locals.arg_count)?,
                            direct(dest)?,
                        ))
                    })
                    .flatten()
            })
        else {
            return Ok(None);
        };
        let Some(contract) = owned_text::host_window::Contract::discover(source, body, records)?
        else {
            return Ok(None);
        };
        let index = vectors::index::Plan::build(body, raw, records)?;
        let window = contract.verify_body(body, raw, records, &index)?;
        let original = raw["Structured"]["body"]["statements"]
            .as_array()
            .filter(|raw| raw.len() == statements.len())
            .ok_or("hosted storage suffix requires retained source positions")?;
        let start = loan_at
            .checked_sub(2)
            .ok_or("hosted storage suffix requires fresh call temporaries")?;
        let prepared: Range<_> = start..loan_at + 4;
        let [result_live, loan_live, _, enum_live, enum_copy, call] = statements
            .get(prepared)
            .ok_or("hosted storage suffix requires the original preparation and call")?
        else {
            unreachable!("six statements selected");
        };
        let (
            l::StatementKind::StorageLive(result),
            l::StatementKind::StorageLive(loan),
            l::StatementKind::StorageLive(enum_temp),
            l::StatementKind::Assign(target, l::Rvalue::Use(l::Operand::Copy(value, _), mode)),
            l::StatementKind::Call(call),
        ) = (
            &result_live.kind,
            &loan_live.kind,
            &enum_live.kind,
            &enum_copy.kind,
            &call.kind,
        )
        else {
            return Err(
                "hosted storage suffix requires a checked enum copy and storage call".into(),
            );
        };

        let Some(carried) = direct(value) else {
            return Err("hosted storage suffix requires one direct enum value".into());
        };
        let copied = records.enums.require_copy_operand(
            value.ty.get(),
            &original[loan_at + 2]["kind"]["Assign"][1]["Use"][0]["Copy"][1],
        )?;
        let arity = body.locals.arg_count;
        if [*result, *loan, *enum_temp, carried]
            .into_iter()
            .collect::<BTreeSet<_>>()
            .len()
            != 4
            || [*result, *loan, *enum_temp, carried]
                .into_iter()
                .any(|id| id <= arity)
            || *loan != destination
            || direct(target) != Some(*enum_temp)
            || !matches!(target.ty.get(), l::Type::Adt(adt) if adt.id == copied)
            || mode != "Yes"
            || direct(&call.dest) != Some(*result)
            || !matches!(call.call.args.as_slice(), [l::Operand::Move(receiver), l::Operand::Move(tag)]
                if direct(receiver) == Some(*loan) && direct(tag) == Some(*enum_temp))
            || !window.allows_unwind(call)
            || original[..start].iter().any(|statement| {
                [owner, *result, *loan, *enum_temp]
                    .into_iter()
                    .any(|id| local_place_occurrences(statement, id) != 0)
            })
        {
            return Err(
                "hosted storage suffix requires an untouched inherited owner and one prepared enum"
                    .into(),
            );
        }
        let mut ignored = BTreeSet::new();
        let end = statements
            .iter()
            .position(|statement| window.allows_drop(statement))
            .filter(|&pos| pos > loan_at + 3)
            .ok_or("hosted storage suffix requires the witnessed String release")?;
        ignored.extend([end, end + 1]);
        for (position, statement) in statements.iter().enumerate().skip(loan_at + 4) {
            if matches!(statement.kind, l::StatementKind::StorageDead(id)
                if window.text_views().loans.contains(&id))
            {
                ignored.insert(position);
            }
        }
        Ok(Some(Self {
            start,
            loan: loan_at,
            enum_live: loan_at + 1,
            enum_copy: loan_at + 2,
            call: loan_at + 3,
            enum_value: carried,
            ignored,
        }))
    }
}
