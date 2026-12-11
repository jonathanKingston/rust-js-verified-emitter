//! Storage lifetime facts for checked wire identities.
use super::{RecordContext, Result, l, local_place_occurrences};
use crate::option_bindings::SOME_TAG;
use serde_json::Value;
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Fact {
    Owner,
    Loan(Option<l::Id>), // None means the caller owns the borrowed identity.
}

type Live = BTreeMap<l::Id, Fact>;

fn retire(live: &mut Live, id: l::Id) {
    live.remove(&id);
    live.retain(|_, fact| *fact != Fact::Loan(Some(id)));
}

fn check(live: &Live, slots: &Live, value: &Value) -> Result<()> {
    if slots
        .keys()
        .any(|&id| !live.contains_key(&id) && local_place_occurrences(value, id) != 0)
    {
        return Err("wire use requires a live owner or shared loan".into());
    }
    Ok(())
}

fn loan(live: &Live, place: &l::Place) -> Result<Fact> {
    if let l::PlaceKind::Local(id) = place.kind
        && let Some(fact @ Fact::Loan(_)) = live.get(&id)
    {
        return Ok(*fact);
    }
    Err("wire use requires a live shared loan".into())
}

fn bind(live: &mut Live, id: l::Id, slot: Fact, value: &l::Rvalue) -> Result<()> {
    let fact = match (slot, value) {
        (Fact::Owner, l::Rvalue::Use(l::Operand::Move(place), mode))
            if mode == "Yes"
                && matches!(
                    place.kind,
                    l::PlaceKind::Projection(_, l::Projection::Field(Some(SOME_TAG), 0))
                ) =>
        {
            Fact::Owner
        }
        (Fact::Owner, _) => return Err("wire owner requires the checked Some payload move".into()),
        (Fact::Loan(_), l::Rvalue::Ref(borrow)) => match &borrow.place.kind {
            l::PlaceKind::Local(owner) if live.get(owner) == Some(&Fact::Owner) => {
                Fact::Loan(Some(*owner))
            }
            l::PlaceKind::Projection(parent, l::Projection::Deref) => loan(live, parent)?,
            _ => return Err("wire borrow requires a live owner or shared loan".into()),
        },
        (Fact::Loan(_), l::Rvalue::Use(l::Operand::Copy(place, _), _)) => loan(live, place)?,
        (Fact::Loan(_), l::Rvalue::Use(operand @ l::Operand::Move(place), _)) => {
            let fact = loan(live, place)?;
            consume(live, std::slice::from_ref(operand));
            fact
        }
        _ => return Err("wire reference requires a shared borrow or local loan".into()),
    };
    retire(live, id);
    live.insert(id, fact);
    Ok(())
}

fn consume(live: &mut Live, operands: &[l::Operand]) {
    for operand in operands {
        if let l::Operand::Move(place) = operand
            && let l::PlaceKind::Local(id) = place.kind
        {
            retire(live, id);
        }
    }
}

fn invalidate(statement: &l::Statement, live: &mut Live) {
    match &statement.kind {
        l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => retire(live, *id),
        l::StatementKind::Assign(place, value) => {
            if let l::Rvalue::Use(operand @ l::Operand::Move(_), _) = value {
                consume(live, std::slice::from_ref(operand));
            }
            if let l::PlaceKind::Local(id) = place.kind {
                retire(live, id);
            }
        }
        l::StatementKind::Call(call) => {
            consume(live, &call.call.args);
            if let l::PlaceKind::Local(id) = call.dest.kind {
                retire(live, id);
            }
        }
        l::StatementKind::Drop { place, .. } => {
            if let l::PlaceKind::Local(id) = place.kind {
                retire(live, id);
            }
        }
        l::StatementKind::Switch(switch) => {
            for branch in &switch.branches {
                changed_locals(branch, live);
            }
        }
        l::StatementKind::Loop(body) => changed_locals(body, live),
        _ => {}
    }
}

fn changed_locals(block: &l::Block, live: &mut Live) {
    for statement in &block.statements {
        invalidate(statement, live);
    }
}

fn intersect(facts: &mut Option<Live>, edge: Live) {
    if let Some(facts) = facts {
        facts.retain(|id, fact| edge.get(id) == Some(fact));
    } else {
        *facts = Some(edge);
    }
}

// The tail and any Break/Continue enter an ordinary successor. A terminal
// return or panic cannot carry an invalidation back into the loop or its suffix.
// Nested loops conservatively invalidate all their syntactically written facts.
fn normal_edges(block: &l::Block, mut live: Live, exits: &mut Option<Live>) -> Option<Live> {
    for statement in &block.statements {
        match &statement.kind {
            l::StatementKind::Return | l::StatementKind::Panic(_) => return None,
            l::StatementKind::Break(_) | l::StatementKind::Continue(_) => {
                intersect(exits, live);
                return None;
            }
            l::StatementKind::Switch(switch) => {
                let mut join = None;
                for branch in &switch.branches {
                    if let Some(edge) = normal_edges(branch, live.clone(), exits) {
                        intersect(&mut join, edge);
                    }
                }
                live = join?;
            }
            _ => invalidate(statement, &mut live),
        }
    }
    Some(live)
}

fn loop_facts(body: &l::Block, live: &mut Live) {
    let mut exits = None;
    if let Some(tail) = normal_edges(body, live.clone(), &mut exits) {
        intersect(&mut exits, tail);
    }
    if let Some(exits) = exits {
        *live = exits;
    } else {
        // The original conservative rule applies when no ordinary successor
        // was found, because the caller also checks the retained source suffix.
        changed_locals(body, live);
    }
}

fn walk(block: &l::Block, source: &Value, slots: &Live, live: &mut Live) -> Result<bool> {
    let originals = source["statements"]
        .as_array()
        .ok_or("missing original wire block")?;
    if originals.len() != block.statements.len() {
        return Err("wire statement inventory mismatch".into());
    }
    let mut reaches_end = true;
    for (statement, original) in block.statements.iter().zip(originals) {
        let kind = &original["kind"];
        match &statement.kind {
            l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => {
                retire(live, *id)
            }
            l::StatementKind::Assign(place, value)
                if let l::PlaceKind::Local(id) = place.kind
                    && let Some(&slot) = slots.get(&id) =>
            {
                check(live, slots, &kind["Assign"][1])?;
                bind(live, id, slot, value)?;
            }
            l::StatementKind::Call(call) => {
                check(live, slots, kind)?;
                consume(live, &call.call.args);
            }
            l::StatementKind::Drop { place, .. } => {
                check(live, slots, kind)?;
                if let l::PlaceKind::Local(id) = place.kind {
                    retire(live, id);
                }
            }
            l::StatementKind::Switch(switch) => {
                let source = &kind["Switch"];
                check(live, slots, &source["data"])?;
                let mut merged: Option<Live> = None;
                for (index, branch) in switch.branches.iter().enumerate() {
                    let mut exit = live.clone();
                    if walk(branch, &source["branches"][index], slots, &mut exit)? {
                        if let Some(merged) = &mut merged {
                            merged.retain(|id, fact| exit.get(id) == Some(fact));
                        } else {
                            merged = Some(exit);
                        }
                    }
                }
                if let Some(merged) = merged {
                    *live = merged;
                } else {
                    reaches_end = false;
                }
            }
            l::StatementKind::Loop(body) => {
                // Only facts unaffected by every iteration survive a back edge.
                loop_facts(body, live);
                walk(body, &kind["Loop"], slots, &mut live.clone())?;
            }
            l::StatementKind::Return
            | l::StatementKind::Panic(_)
            | l::StatementKind::Break(_)
            | l::StatementKind::Continue(_) => {
                check(live, slots, kind)?;
                reaches_end = false;
            }
            _ => check(live, slots, kind)?,
        }
    }
    Ok(reaches_end)
}

pub(super) fn validate(
    body: &l::StructuredBody,
    source: &Value,
    records: &RecordContext<'_>,
) -> Result<()> {
    if !records.wire_scope {
        return Ok(());
    }
    let slots: Live = body
        .locals
        .locals
        .iter()
        .filter_map(|local| {
            let fact = match local.ty.get() {
                l::Type::Ref(_, pointee, l::Mutability::Shared)
                    if records.is_wire(pointee.get()) =>
                {
                    Fact::Loan(None)
                }
                ty if records.is_wire(ty) => Fact::Owner,
                _ => return None,
            };
            Some((local.index, fact))
        })
        .collect();
    if slots.is_empty() {
        return Ok(());
    }
    let mut live = slots
        .iter()
        .filter_map(|(&id, &fact)| (id != 0 && id <= body.locals.arg_count).then_some((id, fact)))
        .collect();
    walk(&body.body, &source["Structured"]["body"], &slots, &mut live).map(|_| ())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn block(kinds: impl IntoIterator<Item = l::StatementKind>) -> l::Block {
        l::Block {
            statements: kinds
                .into_iter()
                .map(|kind| l::Statement { kind })
                .collect(),
        }
    }

    fn branch(right: l::StatementKind) -> l::StatementKind {
        use l::StatementKind::*;
        let data = l::SwitchData {
            scrutinee: l::Scrutinee::Value(l::Operand::Const(l::Untagged::Untagged(l::Constant {
                kind: l::ConstantKind::Bool(true),
                ty: l::Untagged::Untagged(l::Type::Scalar(l::Scalar::Bool)),
            }))),
            branches: vec![],
            fallback: None,
        };
        Switch(l::Switch {
            data,
            branches: vec![block([]), block([StorageDead(1), right])],
        })
    }

    #[test]
    fn terminal_release_does_not_retire_the_wire_owner_on_normal_loop_edges() {
        use l::StatementKind::*;
        let before = Live::from([(1, Fact::Owner), (2, Fact::Loan(Some(1)))]);
        let mut alive = before.clone();
        loop_facts(&block([branch(Return), Continue(0)]), &mut alive);
        assert!(alive == before);

        for exit in [Continue(0), Break(0)] {
            let mut alive = before.clone();
            loop_facts(&block([branch(exit), Continue(0)]), &mut alive);
            assert!(alive.is_empty());
        }
    }
}
