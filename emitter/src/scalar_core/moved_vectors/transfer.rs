//! One fresh owned-vector temporary, followed by one record move. This is not
//! general move/drop lowering: both vector drops must already be vacuous.
use super::*;
use std::collections::BTreeMap;

pub(super) fn build(
    body: &l::StructuredBody,
    raw: &Value,
    records: &RecordContext<'_>,
    cleanups: &super::super::optional_drops::Plan,
) -> Result<Option<Plan>> {
    let mut transfers = vec![];
    for (index, s) in body.body.statements.iter().enumerate() {
        if let l::StatementKind::Assign(dest, l::Rvalue::Use(l::Operand::Move(source), _)) = &s.kind
            && records.vectors.element(source.ty.get())?.is_some()
        {
            let (l::PlaceKind::Local(from), l::PlaceKind::Local(to)) = (&source.kind, &dest.kind)
            else {
                return Err("owned Vec transfer requires fresh locals".into());
            };
            transfers.push((index, *from, *to, source, dest));
        }
    }
    if transfers.is_empty() {
        return Ok(None);
    }
    let [(transfer, from, to, source, dest)] = transfers.as_slice() else {
        return Err("owned Vec requires exactly one fresh transfer".into());
    };
    if from == to
        || *from <= body.locals.arg_count
        || *to <= body.locals.arg_count
        || records.ty(source.ty.get())? != records.ty(dest.ty.get())?
    {
        return Err("owned Vec transfer requires fresh matching locals".into());
    }
    let raw_statements = raw["Structured"]["body"]["statements"]
        .as_array()
        .ok_or("missing vector transfer body")?;
    if raw_statements[*transfer]["kind"]["Assign"][1]["Use"][1] != "Yes" {
        return Err("owned Vec transfer requires an exact move".into());
    }
    let count = raw["Structured"]["bound_body_regions"]
        .as_u64()
        .ok_or("missing vector transfer regions")?;
    let ids = [*from, *to];
    let mut live = BTreeMap::new();
    let mut dead = BTreeMap::new();
    let mut drops = BTreeMap::new();
    let mut construct = None;
    let mut record_move = None;
    for (index, (statement, raw_statement)) in
        body.body.statements.iter().zip(raw_statements).enumerate()
    {
        if matches!(
            statement.kind,
            l::StatementKind::Loop(_) | l::StatementKind::Switch(_)
        ) {
            return Err("owned Vec transfer requires straight-line ownership".into());
        }
        let mut allowed = [0, 0];
        match &statement.kind {
            l::StatementKind::StorageLive(id) if ids.contains(id) => {
                if live.insert(*id, index).is_some() {
                    return Err("owned Vec transfer repeats StorageLive".into());
                }
            }
            l::StatementKind::StorageDead(id) if ids.contains(id) => {
                if dead.insert(*id, index).is_some() {
                    return Err("owned Vec transfer repeats StorageDead".into());
                }
            }
            l::StatementKind::Call(call)
                if records.vectors.validate_new_call(call, cleanups.call_has_elidable_cleanup(call))?
                    && matches!(call.dest.kind, l::PlaceKind::Local(id) if id == *from) =>
            {
                if construct.replace(index).is_some() {
                    return Err("owned Vec transfer repeats construction".into());
                }
                allowed[0] = 1;
            }
            l::StatementKind::Assign(_, l::Rvalue::Use(l::Operand::Move(_), _))
                if index == *transfer =>
            {
                allowed = [1, 1];
            }
            l::StatementKind::Assign(
                destination,
                l::Rvalue::Aggregate(l::Aggregate::Adt(adt, None, None), fields),
            ) if fields.iter().any(|field| {
                matches!(field, l::Operand::Move(p) if matches!(p.kind, l::PlaceKind::Local(id) if id == *to))
            }) =>
            {
                let l::PlaceKind::Local(destination_id) = destination.kind else {
                    return Err("owned Vec transfer needs fresh record result".into());
                };
                let record = records.adt(adt)?;
                if ids.contains(&destination_id)
                    || (destination_id != 0 && destination_id <= body.locals.arg_count)
                    || records.ty(destination.ty.get())? != c::Type::Record(record)
                    || raw_statements[..index].iter().any(|previous| {
                        super::super::local_place_occurrences(previous, destination_id) != 0
                    })
                    || record_move.replace(index).is_some()
                {
                    return Err("owned Vec transfer needs one fresh record result".into());
                }
                allowed[1] = 1;
            }
            l::StatementKind::Assign(_, l::Rvalue::Ref(borrow))
                if records.vectors.element(borrow.place.ty.get())?.is_some() =>
            {
                // Full adjacent-loan planning runs before this ownership proof.
                let place = &raw_statement["kind"]["Assign"][1]["Ref"]["place"];
                for (slot, id) in ids.iter().enumerate() {
                    allowed[slot] = super::super::local_place_occurrences(place, *id);
                }
                if index >= *transfer && allowed[0] != 0 {
                    return Err("owned Vec loan reads moved source".into());
                }
                if allowed[1] != 0 {
                    return Err("owned Vec transfer temporary cannot be borrowed".into());
                }
            }
            l::StatementKind::Borrowck(l::Borrowck::FakeRead(place))
                if matches!(place.kind, l::PlaceKind::Local(id) if id == *from) =>
            {
                if index >= *transfer {
                    return Err("owned Vec reads moved source".into());
                }
                allowed[0] = 1;
            }
            l::StatementKind::Call(call) if records.vectors.validate_len_call(call)? => {
                let cleanup = &raw_statement["kind"]["Call"]["on_unwind"];
                for (slot, id) in ids.iter().enumerate() {
                    allowed[slot] = super::super::local_place_occurrences(cleanup, *id);
                }
            }
            l::StatementKind::Drop { place, fn_ptr, kind, on_unwind }
                if matches!(place.kind, l::PlaceKind::Local(id) if ids.contains(&id)) =>
            {
                let l::PlaceKind::Local(id) = place.kind else { unreachable!() };
                if !records.vectors.validate_drop_metadata(place, fn_ptr, kind)?
                    || drops.insert(id, index).is_some()
                {
                    return Err("owned Vec transfer repeats a drop".into());
                }
                check_region(fn_ptr, count)?;
                check_cleanup(on_unwind, &ids, body, count, records)?;
                for (slot, id) in ids.iter().enumerate() {
                    allowed[slot] = super::super::local_place_occurrences(raw_statement, *id);
                }
            }
            _ => {}
        }
        for (slot, id) in ids.iter().enumerate() {
            if super::super::local_place_occurrences(raw_statement, *id) != allowed[slot] {
                return Err("owned Vec transfer has an extra use or alias".into());
            }
        }
    }
    let construct = construct.ok_or("owned Vec transfer needs one construction")?;
    let record_move = record_move.ok_or("owned Vec transfer needs one record move")?;
    let required = |map: &BTreeMap<l::Id, usize>, id| {
        map.get(&id)
            .copied()
            .ok_or("owned Vec transfer missing lifetime/drop event".to_owned())
    };
    let (live_from, live_to, drop_from, drop_to, dead_from, dead_to) = (
        required(&live, *from)?,
        required(&live, *to)?,
        required(&drops, *from)?,
        required(&drops, *to)?,
        required(&dead, *from)?,
        required(&dead, *to)?,
    );
    if !(live_from < construct
        && construct < *transfer
        && live_to < *transfer
        && *transfer < record_move
        && *transfer < drop_from
        && record_move < drop_to
        && drop_from < dead_from
        && drop_to < dead_to)
    {
        return Err("owned Vec transfer drops live ownership or has invalid order".into());
    }
    // The fresh transfer local must have no occurrence before its sole binding.
    if raw_statements[..*transfer]
        .iter()
        .any(|r| super::super::local_place_occurrences(r, *to) != 0)
    {
        return Err("owned Vec transfer destination is already used".into());
    }
    // Every nested cleanup drop must refer to ownership already transferred at
    // the top-level drop site; no unknown live value or arbitrary cleanup runs.
    for (id, index) in &drops {
        let l::StatementKind::Drop { on_unwind, .. } = &body.body.statements[*index].kind else {
            unreachable!()
        };
        let raw_cleanup = on_unwind.to_owned();
        if raw_cleanup["statements"].as_array().is_some_and(|ss| {
            ss.iter()
                .any(|s| super::super::local_place_occurrences(s, *to) > 0)
        }) && *index <= record_move
        {
            return Err("owned Vec cleanup may drop live transfer".into());
        }
        if *id == *from && *index <= *transfer {
            return Err("owned Vec cleanup may drop live source".into());
        }
    }
    Ok(Some(Plan {
        moved: BTreeSet::from(ids),
    }))
}
fn check_region(function: &Value, count: u64) -> Result<()> {
    if function["generics"]["regions"][0]["Body"]
        .as_u64()
        .is_none_or(|n| n >= count)
    {
        return Err("owned Vec cleanup region out of scope".into());
    }
    Ok(())
}
fn check_cleanup(
    raw: &Value,
    ids: &[l::Id; 2],
    body: &l::StructuredBody,
    count: u64,
    records: &RecordContext<'_>,
) -> Result<()> {
    let ss = raw["statements"]
        .as_array()
        .ok_or("owned Vec cleanup missing statements")?;
    let Some((last, prefix)) = ss.split_last() else {
        return Err("owned Vec cleanup missing resume".into());
    };
    if last["kind"] != "UnwindResume" {
        return Err("owned Vec cleanup needs final resume".into());
    }
    let mut seen = BTreeSet::new();
    for s in prefix {
        let parsed: l::Statement = serde_json::from_value(s.clone()).map_err(|e| e.to_string())?;
        let l::StatementKind::Drop {
            place,
            fn_ptr,
            kind,
            on_unwind,
        } = parsed.kind
        else {
            return Err("owned Vec cleanup refuses other effects".into());
        };
        let l::PlaceKind::Local(id) = place.kind else {
            return Err("owned Vec cleanup requires known moved local".into());
        };
        let local = body
            .locals
            .locals
            .iter()
            .find(|l| l.index == id)
            .ok_or("owned Vec cleanup unknown local")?;
        if !ids.contains(&id)
            || !seen.insert(id)
            || records.ty(place.ty.get())? != records.ty(local.ty.get())?
            || !records
                .vectors
                .validate_drop_metadata(&place, &fn_ptr, &kind)?
        {
            return Err("owned Vec cleanup requires matching moved vector".into());
        }
        check_region(&fn_ptr, count)?;
        let panic = records
            .vectors
            .panic_in_cleanup
            .ok_or("missing panic-in-cleanup provenance")?;
        if !matches!(on_unwind["statements"].as_array().map(Vec::as_slice),Some([only]) if only["kind"]==json!({"UnwindTerminate":["InCleanup",{"id":panic,"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}}]}))
        {
            return Err("owned Vec cleanup termination mismatch".into());
        }
    }
    Ok(())
}
