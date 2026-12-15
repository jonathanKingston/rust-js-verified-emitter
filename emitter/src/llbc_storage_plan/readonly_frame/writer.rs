//! A readonly writer borrows a fresh product, then the text produced from
//! it. On a failed call the destination has not been initialized. On a
//! failed drop the released slot has already left the cleanup inventory.
//! optional_drops separately authenticates the glue and double unwind.
use super::{BTreeMap, BTreeSet, Result, Shape, l, local};
use l::StatementKind as S;

const ERROR: &str = "readonly writer requires exact live owner cleanup";

fn cleanup(block: &l::Block, live: &[l::Id]) -> Result<()> {
    let (drops, tail) = block.statements.split_at_checked(live.len()).ok_or(ERROR)?;
    if !matches!(
        tail,
        [
            l::Statement {
                kind: S::StorageDead(1)
            },
            l::Statement {
                kind: S::UnwindResume
            }
        ]
    ) || !drops
        .iter()
        .zip(live.iter().rev())
        .all(|(s, id)| matches!(&s.kind, S::Drop {place,..} if local(place)==Some(*id)))
    {
        return Err(ERROR.into());
    }
    Ok(())
}

pub(in crate::llbc_storage_plan) fn check(
    block: &l::Block,
    locals: &BTreeMap<l::Id, Shape>,
) -> Result<()> {
    walk(block, locals, &[], &BTreeSet::new())
}

fn walk(
    block: &l::Block,
    locals: &BTreeMap<l::Id, Shape>,
    incoming: &[l::Id],
    previously_released: &BTreeSet<l::Id>,
) -> Result<()> {
    let mut live = incoming.to_vec();
    let mut released = previously_released.clone();
    for statement in &block.statements {
        match &statement.kind {
            S::Call(call) => {
                if call.call.args.iter().any(|arg| matches!(arg,
                    l::Operand::Move(p) | l::Operand::Copy(p, _) if released.contains(&super::reservation::root(p)))) {
                    return Err(ERROR.into());
                }
                cleanup(&call.on_unwind, &live)?;
                let dest = local(&call.dest).ok_or(ERROR)?;
                if matches!(
                    locals.get(&dest),
                    Some(Shape::Record(_) | Shape::String | Shape::Result { .. })
                ) {
                    if dest <= 1 || live.contains(&dest) || released.contains(&dest) {
                        return Err(ERROR.into());
                    }
                    live.push(dest);
                }
            }
            S::Drop {
                place, on_unwind, ..
            } => {
                let id = local(place).ok_or(ERROR)?;
                let pos = live.iter().position(|&slot| slot == id).ok_or(ERROR)?;
                if incoming.contains(&id) || !released.insert(id) {
                    return Err(ERROR.into());
                }
                live.remove(pos);
                let unwind = serde_json::from_value(on_unwind.clone()).map_err(|_| ERROR)?;
                cleanup(&unwind, &live)?;
            }
            S::Switch(choice) => {
                for branch in &choice.branches {
                    walk(branch, locals, &live, &released)?;
                }
            }
            S::Assign(dest, value) => {
                let dest = local(dest).ok_or(ERROR)?;
                if live.contains(&dest)
                    || released.contains(&dest)
                    || super::reservation::read_places(value)
                        .into_iter()
                        .any(|p| released.contains(&super::reservation::root(p)))
                {
                    return Err(ERROR.into());
                }
            }
            S::StorageLive(id) | S::StorageDead(id) if live.contains(id) => {
                return Err(ERROR.into());
            }
            S::Borrowck(l::Borrowck::FakeRead(p))
                if released.contains(&super::reservation::root(p)) =>
            {
                return Err(ERROR.into());
            }
            S::Return if !live.is_empty() => return Err(ERROR.into()),
            S::Loop(_) | S::Panic(_) => return Err(ERROR.into()),
            _ => {}
        }
    }
    if live != incoming {
        return Err(ERROR.into());
    }
    Ok(())
}
