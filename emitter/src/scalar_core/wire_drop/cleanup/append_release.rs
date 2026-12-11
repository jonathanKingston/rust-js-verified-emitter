//! Checked generated releases at one projected push of a freshly built row.
use super::*;
use crate::scalar_core::wire_drop::check_pointer;

const APPEND_RELEASE: &str =
    "private loop append requires ordered allocation-only element and owner cleanup";

pub(super) struct Sites<'body> {
    pub(super) append: &'body l::CallStatement,
    pub(super) aggregate: &'body l::Statement,
    pub(super) moved_title: l::Id,
    pub(super) drop_title: &'body l::Statement,
}

pub(super) fn check<'body>(
    block: &'body l::Block,
    raw: &[Value],
    reservation: usize,
    push: *const l::CallStatement,
    witness: &Witness<'_, '_>,
    owner: l::Id,
) -> Result<Option<Sites<'body>>> {
    let Some((position, append)) = block
        .statements
        .iter()
        .enumerate()
        .skip(reservation + 1)
        .find_map(|(position, statement)| match &statement.kind {
            l::StatementKind::Call(call) if ptr::from_ref(call) == push => Some((position, call)),
            _ => None,
        })
    else {
        return Ok(None);
    };
    let [_, l::Operand::Move(task)] = append.call.args.as_slice() else {
        return Ok(None);
    };
    let Some((task, task_type)) = witness.local_type(task) else {
        return Ok(None);
    };
    if task == owner || !witness.owned.contains(&task) {
        return Ok(None);
    }
    let start = reservation + 1;
    let preparation = &block.statements[start..position];
    let mut aggregates = preparation
        .iter()
        .enumerate()
        .filter_map(|(index, statement)| {
            let l::StatementKind::Assign(
                dest,
                l::Rvalue::Aggregate(l::Aggregate::Adt(adt, None, None), operands),
            ) = &statement.kind
            else {
                return None;
            };
            (witness.local_type(dest) == Some((task, task_type)) && adt == task_type)
                .then_some((index, statement, operands))
        });
    let Some((aggregate_position, aggregate, fields)) = aggregates.next() else {
        return Ok(None);
    };
    if aggregates.next().is_some() {
        return Ok(None);
    }
    let Some((title, title_type)) = moved_string(witness, task_type, fields)? else {
        return Ok(None);
    };
    if title <= witness.arguments || title == task || title == owner {
        return Err(APPEND_RELEASE.into());
    }
    let Some(drop_title) = preparation.get(aggregate_position + 1) else {
        return Err(APPEND_RELEASE.into());
    };
    let l::StatementKind::Drop {
        place,
        fn_ptr,
        kind,
        on_unwind,
    } = &drop_title.kind
    else {
        return Err(APPEND_RELEASE.into());
    };
    if witness.local_type(place) != Some((title, title_type)) {
        return Err(APPEND_RELEASE.into());
    }
    let glue = witness
        .records
        .wire_releases
        .string_destructor()
        .ok_or("private append requires the standard String destructor")?;
    check_pointer(
        fn_ptr,
        kind,
        "Conditional",
        glue,
        serde_json::json!([]),
        witness.bound,
    )?;
    let Some(l::Type::Adt(owner_type)) = witness.locals.get(&owner) else {
        return Err(APPEND_RELEASE.into());
    };
    let mut constructors = preparation[..aggregate_position]
        .iter()
        .enumerate()
        .filter_map(|(index, statement)| match &statement.kind {
            l::StatementKind::Call(call)
                if witness.local_type(&call.dest) == Some((title, title_type)) =>
            {
                Some((index, call))
            }
            _ => None,
        });
    let (constructor_position, constructor) = constructors.next().ok_or(APPEND_RELEASE)?;
    if constructors.next().is_some()
        || !witness
            .records
            .owned_text
            .validate_from_str_call(constructor, true)?
        || !matches!(checked_text_argument(witness, constructor), Some(input)
            if constructor_position + 2 == aggregate_position
            && matches!(preparation[constructor_position + 1].kind,
                l::StatementKind::StorageDead(id) if id == input))
        || witness
            .cleanup(
                constructor,
                &BTreeMap::from([(owner, Allocation::Initialized(None))]),
                true,
            )
            .transpose()?
            .is_none()
    {
        return Err(APPEND_RELEASE.into());
    }
    check_preparation(
        preparation,
        &raw[start..position],
        (task, title),
        constructor_position,
        aggregate_position,
    )?;

    let mut ended = BTreeSet::new();
    if !preparation[aggregate_position + 2..]
        .iter()
        .all(|statement| {
            matches!(statement.kind, l::StatementKind::StorageDead(id)
            if id != task && id != owner && witness.locals.contains_key(&id) && ended.insert(id))
        })
        || !matches!(block.statements.get(position + 1), Some(l::Statement {
        kind: l::StatementKind::StorageDead(id)
    }) if *id == task)
    {
        return Err(APPEND_RELEASE.into());
    }

    let unwind: l::Block = serde_json::from_value(on_unwind.clone()).map_err(|_| APPEND_RELEASE)?;
    check_cleanup(witness, &unwind, [(task, task_type), (owner, owner_type)])?;
    check_cleanup(
        witness,
        &append.on_unwind,
        [(task, task_type), (owner, owner_type)],
    )?;
    Ok(Some(Sites {
        append,
        aggregate,
        moved_title: title,
        drop_title,
    }))
}

fn moved_string<'a>(
    witness: &'a Witness<'_, '_>,
    product: &l::Adt,
    fields: &[l::Operand],
) -> Result<Option<(l::Id, &'a l::Adt)>> {
    if witness
        .records
        .wire_releases
        .field(product.id, fields.len())
        .is_some()
    {
        return Ok(None);
    }
    let mut title = None;
    let mut distinct = BTreeSet::new();
    for (index, operand) in fields.iter().enumerate() {
        let l::Operand::Move(place) = operand else {
            return Ok(None);
        };
        let l::PlaceKind::Local(id) = place.kind else {
            return Ok(None);
        };
        if !distinct.insert(id) {
            return Err(APPEND_RELEASE.into());
        }
        let Some(expected) = witness.records.wire_releases.field(product.id, index) else {
            return Ok(None);
        };
        let Some(declared) = witness.locals.get(&id) else {
            return Ok(None);
        };
        let raw_u32 = |ty: &l::Type| {
            matches!(ty,
            l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(width))) if width == "U32")
        };
        match expected {
            l::Type::Scalar(l::Scalar::Bool)
                if matches!(declared, l::Type::Scalar(l::Scalar::Bool))
                    && matches!(place.ty.get(), l::Type::Scalar(l::Scalar::Bool)) => {}
            expected if raw_u32(expected) && raw_u32(declared) && raw_u32(place.ty.get()) => {}
            l::Type::Adt(record) if witness.records.owned_text.is_string(expected) => {
                let Some((_, actual)) = witness.local_type(place) else {
                    return Err(APPEND_RELEASE.into());
                };
                if actual != record || title.replace((id, actual)).is_some() {
                    return Err(APPEND_RELEASE.into());
                }
            }
            _ => return Ok(None),
        }
    }
    Ok(title)
}

fn checked_text_argument(
    witness: &Witness<'_, '_>,
    constructor: &l::CallStatement,
) -> Option<l::Id> {
    let [l::Operand::Move(input)] = constructor.call.args.as_slice() else {
        return None;
    };
    let l::PlaceKind::Local(id) = input.kind else {
        return None;
    };
    let l::Function::Regular(target) = &constructor.call.func;
    (matches!((input.ty.get(), witness.locals.get(&id)),
        (l::Type::Ref(region, ty, l::Mutability::Shared), Some(l::Type::Ref(original, declared, l::Mutability::Shared)))
        if region == original && crate::scalar_core::wire_views::body_region(region, witness.bound)
            && witness.records.owned_text.canonical_str(ty.get())
            && witness.records.owned_text.canonical_str(declared.get()))
        && crate::scalar_core::wire_views::body_region(
            &target.generics["regions"][0],
            witness.bound,
        )).then_some(id)
}

fn check_preparation(
    preparation: &[l::Statement],
    raw: &[Value],
    (task, title): (l::Id, l::Id),
    constructor: usize,
    aggregate: usize,
) -> Result<()> {
    let mut live = BTreeSet::new();
    let mut ended_title = false;
    for (index, (statement, original)) in preparation.iter().zip(raw).enumerate() {
        let kind = &original["kind"];
        match statement.kind {
            l::StatementKind::StorageLive(id) if id == task || id == title => {
                let before_initialization = if id == task {
                    index < aggregate
                } else {
                    index < constructor
                };
                if !before_initialization || !live.insert(id) {
                    return Err(APPEND_RELEASE.into());
                }
            }
            l::StatementKind::StorageDead(id) if id == task || id == title => {
                if id != title || index <= aggregate + 1 || ended_title {
                    return Err(APPEND_RELEASE.into());
                }
                ended_title = true;
            }
            _ if index == constructor => {
                if !live.contains(&title) {
                    return Err(APPEND_RELEASE.into());
                }
            }
            _ if index == aggregate => {
                if !live.contains(&task) {
                    return Err(APPEND_RELEASE.into());
                }
            }
            _ if index == aggregate + 1 => {}
            _ => {
                let unescaped = |original| {
                    [task, title]
                        .into_iter()
                        .all(|id| local_place_occurrences(original, id) == 0)
                };
                let no_access = match statement.kind {
                    l::StatementKind::Call(_) => {
                        unescaped(&kind["Call"]["call"]) && unescaped(&kind["Call"]["dest"])
                    }
                    l::StatementKind::Drop { .. } => unescaped(&kind["Drop"]["place"]),
                    _ => unescaped(kind),
                };
                if !no_access {
                    return Err(APPEND_RELEASE.into());
                }
            }
        }
    }
    if !ended_title {
        return Err(APPEND_RELEASE.into());
    }
    Ok(())
}

fn check_cleanup(
    witness: &Witness<'_, '_>,
    block: &l::Block,
    owned: [(l::Id, &l::Adt); 2],
) -> Result<()> {
    let [element, owner, tail @ ..] = block.statements.as_slice() else {
        return Err(APPEND_RELEASE.into());
    };
    let Some((resume, ends)) = tail.split_last() else {
        return Err(APPEND_RELEASE.into());
    };
    let mut dead = BTreeSet::new();
    if !matches!(resume.kind, l::StatementKind::UnwindResume)
        || !ends.iter().all(|statement| {
            matches!(statement.kind, l::StatementKind::StorageDead(id)
            if witness.locals.contains_key(&id) && dead.insert(id))
        })
    {
        return Err(APPEND_RELEASE.into());
    }
    for (statement, (id, adt)) in [element, owner].into_iter().zip(owned) {
        let l::StatementKind::Drop {
            place,
            fn_ptr,
            kind,
            on_unwind,
        } = &statement.kind
        else {
            return Err(APPEND_RELEASE.into());
        };
        if witness.local_type(place) != Some((id, adt))
            || !witness
                .records
                .wire_releases
                .accepts(adt, fn_ptr, kind, witness.bound)?
        {
            return Err(APPEND_RELEASE.into());
        }
        witness
            .records
            .option_drops
            .check_double_unwind(on_unwind, &witness.locals)?;
        Witness::same_storage_ends(on_unwind, ends)?;
    }
    Ok(())
}
