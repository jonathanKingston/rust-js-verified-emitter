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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Ownership {
    Occupied,
    Vacant,
    Unknown,
}

fn meet(join: &mut Option<Ownership>, incoming: Ownership) {
    *join = Some(match *join {
        None => incoming,
        Some(previous) if previous == incoming => previous,
        Some(_) => Ownership::Unknown,
    });
}

pub(super) struct Proof {
    pub(super) cleanup: Cleanup,
    pub(super) occupied_exit: bool,
}

struct Loop<'a, 'scope, 'source> {
    witness: &'a Witness<'scope, 'source>,
    owner: l::Id,
    valid: bool,
    has_backedge: bool,
    exits: Option<Ownership>,
    cleanup: Cleanup,
}

pub(super) fn prove(
    body: &l::Block,
    raw: &Value,
    witness: &Witness<'_, '_>,
    owner: l::Id,
) -> Result<Option<Proof>> {
    let mut proof = Loop {
        witness,
        owner,
        valid: true,
        has_backedge: false,
        exits: None,
        cleanup: Cleanup::default(),
    };
    if let Some(state) = proof.path(body, raw, Ownership::Occupied)? {
        proof.backedge(state);
    }
    Ok((proof.valid && proof.has_backedge).then_some(Proof {
        cleanup: proof.cleanup,
        occupied_exit: proof.exits == Some(Ownership::Occupied),
    }))
}

impl Loop<'_, '_, '_> {
    fn backedge(&mut self, state: Ownership) {
        self.valid &= state == Ownership::Occupied;
        self.has_backedge = true;
    }

    // Ownership cannot be regained within the checked loop. A successful
    // iteration supplies the same occupied local at every normal backedge.
    fn path(
        &mut self,
        block: &l::Block,
        raw: &Value,
        mut state: Ownership,
    ) -> Result<Option<Ownership>> {
        let originals = raw["statements"]
            .as_array()
            .ok_or("missing original loop cleanup scope")?;
        if originals.len() != block.statements.len() {
            return Err("private loop cleanup source statement inventory mismatch".into());
        }
        let owner = self.owner;
        let touches = |value: &Value| local_place_occurrences(value, owner) != 0;
        let forget = |state, value| {
            if touches(value) {
                Ownership::Unknown
            } else {
                state
            }
        };
        let mut pending = BTreeMap::new();
        for (position, (statement, original)) in block.statements.iter().zip(originals).enumerate()
        {
            match &statement.kind {
                l::StatementKind::Switch(switch) => {
                    let original = &original["kind"]["Switch"];
                    let entry = forget(state, &original["data"]);
                    let mut fallthrough = None;
                    for (index, branch) in switch.branches.iter().enumerate() {
                        if let Some(after) =
                            self.path(branch, &original["branches"][index], entry)?
                        {
                            meet(&mut fallthrough, after);
                        }
                    }
                    let Some(merged) = fallthrough else {
                        return Ok(None);
                    };
                    state = merged;
                }
                l::StatementKind::Continue(0) => {
                    self.backedge(state);
                    return Ok(None);
                }
                l::StatementKind::Break(0) => {
                    meet(&mut self.exits, state);
                    return Ok(None);
                }
                l::StatementKind::Return | l::StatementKind::Panic(_) => return Ok(None),
                l::StatementKind::Break(_)
                | l::StatementKind::Continue(_)
                | l::StatementKind::Loop(_) => {
                    self.valid = false;
                    return Ok(None);
                }
                l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => {
                    if *id == owner {
                        state = Ownership::Unknown;
                    }
                }
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(_)) => {}
                l::StatementKind::Call(call) => {
                    let original = &original["kind"]["Call"];
                    state = forget(state, &original["call"]);
                    let activation = ptr::from_ref(call);
                    let reservation = pending.remove(&activation);
                    if state == Ownership::Occupied {
                        // The projection witness proves one straight-line window.
                        // This state cannot regain ownership inside that window.
                        if let Some((site, position_of_reservation)) = reservation {
                            self.cleanup.loop_pushes.insert(site, activation);
                            if let Some(append) = super::append_release::check(
                                block,
                                originals,
                                position_of_reservation,
                                position,
                                call,
                                self.witness,
                                owner,
                            )? {
                                self.cleanup.quiet_calls.insert(activation);
                                self.cleanup
                                    .quiet_drops
                                    .insert(ptr::from_ref(append.drop_title));
                                self.cleanup
                                    .owned_member_moves
                                    .insert(ptr::from_ref(append.aggregate), append.moved_title);
                            }
                        }
                        self.cleanup.record(
                            call,
                            self.witness,
                            &BTreeMap::from([(owner, Allocation::Initialized(None))]),
                            true,
                        )?;
                    }
                    state = forget(state, &original["dest"]);
                }
                l::StatementKind::Drop { .. } => {
                    if state != Ownership::Unknown
                        && self.cleanup.normal_drop(statement, self.witness, owner)?
                    {
                        state = Ownership::Vacant;
                    } else {
                        // A nested exceptional edge does not move this owner.
                        state = forget(state, &original["kind"]["Drop"]["place"]);
                    }
                }
                l::StatementKind::Assign(destination, value) => {
                    let site = ptr::from_ref(statement);
                    if state == Ownership::Occupied
                        && let Some(reservation) = self.witness.reservations.get(&site)
                        && reservation.owner == owner
                    {
                        pending.insert(reservation.push, (site, position));
                    } else if state == Ownership::Occupied
                        && self.move_to_return(destination, value)
                    {
                        state = Ownership::Vacant;
                    } else if state == Ownership::Occupied
                        && self.scalar_field_write(destination, value)
                        && !touches(&original["kind"]["Assign"][1])
                    {
                        // Writing one checked scalar field does not move the product.
                    } else {
                        state = forget(state, original);
                    }
                }
                _ => state = forget(state, original),
            }
        }
        Ok(Some(state))
    }

    fn move_to_return(&self, destination: &l::Place, value: &l::Rvalue) -> bool {
        matches!((self.witness.local_type(destination), value),
            (Some((0, returned)), l::Rvalue::Use(l::Operand::Move(place), mode))
                if mode == "Yes" && self.witness.local_type(place) == Some((self.owner, returned)))
    }

    fn scalar_field_write(&self, destination: &l::Place, value: &l::Rvalue) -> bool {
        let l::PlaceKind::Projection(base, l::Projection::Field(None, field)) = &destination.kind
        else {
            return false;
        };
        let Some((owner, nominal)) = self.witness.local_type(base) else {
            return false;
        };
        let u32_type = |ty: &l::Type| {
            matches!(ty,
            l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(width))) if width == "U32")
        };
        owner == self.owner
            && u32_type(destination.ty.get())
            && self
                .witness
                .records
                .wire_releases
                .field(nominal.id, *field)
                .is_some_and(u32_type)
            && matches!(value, l::Rvalue::Use(_, mode) if mode == "Yes")
    }
}
