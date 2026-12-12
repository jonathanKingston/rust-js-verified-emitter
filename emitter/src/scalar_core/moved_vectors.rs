//! Scoped source ownership check for a fresh vector moved into a record.
use super::{RecordContext, Result, c, l};
use serde_json::{Value, json};
use std::collections::BTreeSet;
mod transfer;

#[derive(Debug, PartialEq, Eq)]
enum Event {
    Live,
    Construct,
    MoveToRecord(l::Id),
    ConditionalDrop,
    Dead,
}

#[derive(Default)]
pub(super) struct Plan {
    moved: BTreeSet<l::Id>,
}

impl Plan {
    pub(super) fn returned(owner: l::Id) -> Self {
        Self {
            moved: BTreeSet::from([owner]),
        }
    }

    pub(super) fn contains(&self, local: l::Id) -> bool {
        self.moved.contains(&local)
    }

    pub(super) fn build(
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
        cleanups: &super::optional_drops::Plan,
    ) -> Result<Self> {
        if let Some(plan) = transfer::build(body, raw, records, cleanups)? {
            return Ok(plan);
        }
        let mut plan = Self::default();
        let statements = &body.body.statements;
        for statement in statements {
            let l::StatementKind::Drop {
                place,
                fn_ptr,
                kind,
                on_unwind,
            } = &statement.kind
            else {
                continue;
            };
            if !records
                .vectors
                .validate_drop_metadata(place, fn_ptr, kind)?
            {
                continue;
            }
            let raw_body = &raw["Structured"];
            let region = fn_ptr
                .pointer("/generics/regions/0/Body")
                .and_then(Value::as_u64);
            if !matches!((region, raw_body["bound_body_regions"].as_u64()),
                (Some(region), Some(count)) if region < count)
            {
                return Err("conditional Vec drop region is out of scope".into());
            }
            let l::PlaceKind::Local(id) = place.kind else {
                return Err("conditional Vec drop requires an unaliased local".into());
            };
            if id <= body.locals.arg_count || !plan.moved.insert(id) {
                return Err("conditional Vec drop requires a unique temporary".into());
            }
            let Some(local) = body.locals.locals.iter().find(|entry| entry.index == id) else {
                return Err("conditional Vec drop references an unknown local".into());
            };
            if records.ty(place.ty.get())? != records.ty(local.ty.get())?
                || !matches!(records.ty(place.ty.get())?, c::Type::Vector(_))
            {
                return Err("conditional Vec drop has an inconsistent local type".into());
            }
            let mut events = Vec::new();
            for (index, statement) in statements.iter().enumerate() {
                if let Some(event) = event(statement, id, records, cleanups)? {
                    events.push((index, event));
                }
            }
            let [
                (live, Event::Live),
                (_, Event::Construct),
                (transfer, Event::MoveToRecord(destination)),
                (_, Event::ConditionalDrop),
                (dead, Event::Dead),
            ] = events.as_slice()
            else {
                return Err(
                    "conditional Vec drop is not proved vacuous after one record move".into(),
                );
            };
            if statements[*live..=*dead].iter().any(|statement| {
                matches!(
                    statement.kind,
                    l::StatementKind::Switch(_) | l::StatementKind::Loop(_)
                )
            }) {
                return Err("conditional Vec drop requires straight-line initialization".into());
            }
            let elided_cleanups = statements
                .iter()
                .zip(
                    raw_body["body"]["statements"]
                        .as_array()
                        .ok_or("missing vector owner body")?,
                )
                .filter(|(statement, _)| cleanups.is_elidable_drop(statement))
                .map(|(_, original)| {
                    super::local_place_occurrences(&original["kind"]["Drop"]["on_unwind"], id)
                })
                .sum::<usize>();
            if super::local_place_occurrences(raw, id)
                != 3 + super::vectors::length::loan_occurrences(raw, id, records)? + elided_cleanups
            {
                return Err(
                    "conditional Vec drop is not proved vacuous after one record move".into(),
                );
            }
            let prior = raw_body["body"]["statements"]
                .as_array()
                .and_then(|statements| statements.get(..*transfer))
                .ok_or("owned Vec move requires exact source statements")?;
            if (*destination != 0 && *destination <= body.locals.arg_count)
                || prior
                    .iter()
                    .any(|statement| super::local_place_occurrences(statement, *destination) != 0)
            {
                return Err("owned Vec move requires a fresh record destination".into());
            }
            super::optional_drops::check_moved_vector_unwind(body, raw, records, id, on_unwind)?;
        }
        Ok(plan)
    }
}

fn event(
    s: &l::Statement,
    id: l::Id,
    records: &RecordContext<'_>,
    cleanups: &super::optional_drops::Plan,
) -> Result<Option<Event>> {
    let local = |place: &l::Place| matches!(place.kind,l::PlaceKind::Local(other) if other == id);
    Ok(match &s.kind {
        l::StatementKind::StorageLive(other) if *other == id => Some(Event::Live),
        l::StatementKind::StorageDead(other) if *other == id => Some(Event::Dead),
        l::StatementKind::Call(call)
            if local(&call.dest)
                && records
                    .vectors
                    .validate_new_call(call, cleanups.call_has_elidable_cleanup(call))? =>
        {
            Some(Event::Construct)
        }
        l::StatementKind::Assign(
            dest,
            l::Rvalue::Aggregate(l::Aggregate::Adt(adt, None, None), fields),
        ) if fields
            .iter()
            .any(|field| matches!(field,l::Operand::Move(place) if local(place))) =>
        {
            let l::PlaceKind::Local(destination) = dest.kind else {
                return Err("owned Vec move requires a fresh record destination".into());
            };
            let record = records.adt(adt)?;
            if destination == id || records.ty(dest.ty.get())? != c::Type::Record(record) {
                return Err("owned Vec move requires an exact record destination".into());
            }
            Some(Event::MoveToRecord(destination))
        }
        l::StatementKind::Drop { place, .. } if local(place) => Some(Event::ConditionalDrop),
        _ => None,
    })
}
