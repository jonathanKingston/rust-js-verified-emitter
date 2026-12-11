//! One already occupied private owner carried unchanged through loop backedges.
use super::*;

pub(super) type Reservations = BTreeMap<*const l::Statement, Reservation>;

#[derive(Clone, Copy)]
pub(super) struct Reservation {
    owner: l::Id,
    push: *const l::CallStatement,
}

pub(super) fn borrows(
    body: &l::StructuredBody,
    raw: &Value,
    records: &RecordContext<'_>,
    locals: &BTreeMap<l::Id, &l::Type>,
) -> (BTreeSet<l::Id>, Reservations) {
    let mut excluded = BTreeSet::new();
    let mut reservations = BTreeMap::new();
    fn walk(
        block: &l::Block,
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
        locals: &BTreeMap<l::Id, &l::Type>,
        excluded: &mut BTreeSet<l::Id>,
        reservations: &mut Reservations,
    ) {
        for (position, statement) in block.statements.iter().enumerate() {
            match &statement.kind {
                l::StatementKind::Assign(_, l::Rvalue::Ref(borrow)) => {
                    let mut root = &borrow.place;
                    while let l::PlaceKind::Projection(parent, _) = &root.kind {
                        root = parent;
                    }
                    let l::PlaceKind::Local(owner) = root.kind else {
                        continue;
                    };
                    let push = match (&borrow.place.kind, root.ty.get(), locals.get(&owner)) {
                        (
                            l::PlaceKind::Projection(base, l::Projection::Field(None, index)),
                            l::Type::Adt(adt),
                            Some(l::Type::Adt(local)),
                        ) if ptr::eq::<l::Place>(&**base, root) && adt == local => records
                            .wire_releases
                            .field(adt.id, *index)
                            .and_then(|field| {
                                crate::scalar_core::vectors::projected_push::cleanup_reservation(
                                    &block.statements,
                                    position,
                                    body,
                                    raw,
                                    &records.vectors,
                                    field,
                                )
                            }),
                        _ => None,
                    };
                    if let Some(push) = push {
                        reservations.insert(
                            ptr::from_ref(statement),
                            Reservation {
                                owner,
                                push: ptr::from_ref(push),
                            },
                        );
                    } else {
                        excluded.insert(owner);
                    }
                }
                l::StatementKind::Switch(switch) => {
                    for branch in &switch.branches {
                        walk(branch, body, raw, records, locals, excluded, reservations);
                    }
                }
                l::StatementKind::Loop(block) => {
                    walk(block, body, raw, records, locals, excluded, reservations);
                }
                _ => {}
            }
        }
    }
    walk(
        &body.body,
        body,
        raw,
        records,
        locals,
        &mut excluded,
        &mut reservations,
    );
    (excluded, reservations)
}

struct Loop<'a, 'scope, 'source> {
    witness: &'a Witness<'scope, 'source>,
    owner: l::Id,
    valid: bool,
    has_backedge: bool,
    cleanup: Cleanup,
}

pub(super) fn prove(
    body: &l::Block,
    raw: &Value,
    witness: &Witness<'_, '_>,
    owner: l::Id,
) -> Result<Option<Cleanup>> {
    let mut proof = Loop {
        witness,
        owner,
        valid: true,
        has_backedge: false,
        cleanup: Cleanup::default(),
    };
    if let Some(alive) = proof.path(body, raw, true)? {
        proof.backedge(alive);
    }
    Ok((proof.valid && proof.has_backedge).then_some(proof.cleanup))
}

impl Loop<'_, '_, '_> {
    fn backedge(&mut self, alive: bool) {
        self.valid &= alive;
        self.has_backedge = true;
    }

    // The owner flag only loses occupancy. A successful one-iteration check
    // therefore supplies the same occupied local at every normal backedge.
    // Return branches contribute nothing to the ordinary join.
    fn path(&mut self, block: &l::Block, raw: &Value, mut alive: bool) -> Result<Option<bool>> {
        let originals = raw["statements"]
            .as_array()
            .ok_or("missing original loop cleanup scope")?;
        if originals.len() != block.statements.len() {
            return Err("private loop cleanup source statement inventory mismatch".into());
        }
        let owner = self.owner;
        let touches = |value: &Value| local_place_occurrences(value, owner) != 0;
        for (statement, original) in block.statements.iter().zip(originals) {
            match &statement.kind {
                l::StatementKind::Switch(switch) => {
                    let original = &original["kind"]["Switch"];
                    let entry = alive && !touches(&original["data"]);
                    let mut fallthrough: Option<bool> = None;
                    for (index, branch) in switch.branches.iter().enumerate() {
                        if let Some(after) =
                            self.path(branch, &original["branches"][index], entry)?
                        {
                            fallthrough = Some(fallthrough.unwrap_or(true) && after);
                        }
                    }
                    let Some(merged) = fallthrough else {
                        return Ok(None);
                    };
                    alive = merged;
                }
                l::StatementKind::Continue(0) => {
                    self.backedge(alive);
                    return Ok(None);
                }
                l::StatementKind::Break(0)
                | l::StatementKind::Return
                | l::StatementKind::Panic(_) => {
                    return Ok(None);
                }
                l::StatementKind::Break(_)
                | l::StatementKind::Continue(_)
                | l::StatementKind::Loop(_) => {
                    self.valid = false;
                    return Ok(None);
                }
                l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => {
                    alive &= *id != self.owner;
                }
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(_)) => {}
                l::StatementKind::Call(call) => {
                    let original = &original["kind"]["Call"];
                    alive &= !touches(&original["call"]);
                    if alive {
                        self.cleanup.record(
                            call,
                            self.witness,
                            &BTreeMap::from([(self.owner, Allocation::Initialized)]),
                            true,
                        )?;
                    }
                    alive &= !touches(&original["dest"]);
                }
                l::StatementKind::Drop { .. } => {
                    // The destructor may unwind through this owner. Its
                    // normal edge touches only the explicitly dropped place.
                    alive &= !touches(&original["kind"]["Drop"]["place"]);
                }
                l::StatementKind::Assign(..) => {
                    let site = ptr::from_ref(statement);
                    if alive
                        && let Some(reservation) = self.witness.reservations.get(&site)
                        && reservation.owner == self.owner
                    {
                        self.cleanup.loop_pushes.insert(site, reservation.push);
                    } else {
                        alive &= !touches(original);
                    }
                }
                _ => alive &= !touches(original),
            }
        }
        Ok(Some(alive))
    }
}
