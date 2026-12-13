//! Bind checked projected append sites to this typed LLBC body.
use super::*;
use crate::llbc_storage_plan::FunctionPlan;
use serde_json::Value;
use std::ptr;

#[derive(Default)]
pub(crate) struct Sites<'body> {
    reservations: BTreeSet<*const l::Statement>,
    calls: BTreeMap<*const l::CallStatement, &'body l::Place>,
    locals: BTreeSet<l::Id>,
    direct: Option<*const l::CallStatement>,
    pub(crate) returned_owner: Option<l::Id>,
    pub(crate) returned_cleanup: BTreeSet<*const l::CallStatement>,
    transfers: BTreeSet<*const l::Operand>,
    pub(super) vacated: BTreeSet<*const l::Statement>,
    checked_capacity: BTreeSet<*const l::CallStatement>,
}

impl<'body> Sites<'body> {
    pub(crate) fn bind(
        structured: &'body l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
        plan: Option<&FunctionPlan>,
    ) -> Result<Self> {
        let body = &structured.body;
        let mut sites = Self::default();
        // Argument-driven fresh vectors are a closed, unhosted path. The
        // older no-input path still needs its explicit Option policy.
        let from_scalar_arguments = structured.locals.arg_count > 0
            && records.shared_profile.is_some()
            && records.host_regions.is_empty()
            && !records.wire_scope;
        let sequence = if let Some(&shape) = records.private_row_producers.get(&ptr::from_ref(raw))
        {
            if plan.is_some() || records.wire_scope || !records.host_regions.is_empty() {
                return Err("private Vec producer requires a closed value frame".into());
            }
            let checked = vectors::fresh_rows::bind(structured, raw, records, shape)?;
            sites
                .transfers
                .extend(checked.moves.into_iter().map(ptr::from_ref));
            sites
                .vacated
                .extend(checked.drops.into_iter().map(ptr::from_ref));
            Some(checked.sequence)
        } else if (records.checked_options && structured.locals.arg_count == 0
            || from_scalar_arguments)
            && plan.is_none()
        {
            vectors::returned::bind(structured, raw, records)?
        } else {
            None
        };
        if let Some(sequence) = sequence {
            sites.returned_owner = Some(sequence.owner);
            sites
                .returned_cleanup
                .extend(sequence.calls.into_iter().map(ptr::from_ref));
            for site in sequence.appends {
                let call = ptr::from_ref(site.call);
                if !sites.reservations.insert(ptr::from_ref(site.reservation))
                    || !sites.locals.insert(site.loan)
                    || sites.calls.insert(call, &site.receiver.place).is_some()
                    || !sites.checked_capacity.insert(call)
                {
                    return Err("duplicate fresh Vec append site".into());
                }
            }
            return Ok(sites);
        }
        for site in plan.into_iter().flat_map(|plan| &plan.vector_appends) {
            if !site
                .max_len_before
                .is_some_and(|length| length < c::VECTOR_APPEND_MAX_LENGTH)
            {
                return Err("projected Vec lowering requires the proven incoming length".into());
            }
            let reservation = body
                .statements
                .get(site.reservation)
                .ok_or("missing planned Vec reservation")?;
            let Some(l::StatementKind::Call(call)) =
                body.statements.get(site.call).map(|s| &s.kind)
            else {
                return Err("missing planned Vec activation".into());
            };
            let l::StatementKind::Assign(destination, l::Rvalue::Ref(borrow)) = &reservation.kind
            else {
                return Err("missing planned Vec loan".into());
            };
            if !matches!(destination.kind, l::PlaceKind::Local(id) if id == site.loan)
                || !matches!(borrow.kind, l::BorrowKind::TwoPhaseMut)
                || !matches!(call.call.args.as_slice(), [l::Operand::Move(receiver), l::Operand::Move(_)]
                    if matches!(receiver.kind, l::PlaceKind::Local(id) if id == site.loan))
                || !sites.reservations.insert(ptr::from_ref(reservation))
                || sites
                    .calls
                    .insert(ptr::from_ref(call), &borrow.place)
                    .is_some()
                || !sites.locals.insert(site.loan)
            {
                return Err("planned Vec activation inventory mismatch".into());
            }
        }
        if records.wire_scope || records.owned_traversal.is_some() {
            let cleanup = wire_drop::Cleanup::build(structured, raw, records)?;
            sites.bind_wire(body, &cleanup, plan)?;
            if records.text_fold(structured) {
                if !sites.calls.is_empty() {
                    return Err("text traversal refuses any vector writes".into());
                }
            } else if records.owned_traversal.is_some() && sites.checked_capacity.len() != 1 {
                return Err("owned traversal requires one witnessed accumulator append".into());
            }
        }
        if sites.calls.is_empty()
            && !records.wire_scope
            && records.owned_traversal.is_none()
            && let Some(site) = vectors::accumulator::find(structured, raw, records)?
        {
            sites.bind_direct(&site)?;
            sites.checked_capacity.insert(ptr::from_ref(site.call));
        }
        Ok(sites)
    }

    fn bind_wire(
        &mut self,
        block: &'body l::Block,
        cleanup: &wire_drop::Cleanup,
        plan: Option<&FunctionPlan>,
    ) -> Result<()> {
        for reservation in &block.statements {
            match &reservation.kind {
                l::StatementKind::Switch(switch) => {
                    for branch in &switch.branches {
                        self.bind_wire(branch, cleanup, plan)?;
                    }
                }
                l::StatementKind::Loop(body) => self.bind_wire(body, cleanup, plan)?,
                l::StatementKind::Assign(destination, l::Rvalue::Ref(borrow)) => {
                    let Some(activation) = cleanup.loop_push(reservation) else {
                        continue;
                    };
                    let l::PlaceKind::Local(loan) = destination.kind else {
                        return Err("wire Vec activation requires its original loan local".into());
                    };
                    let l::PlaceKind::Projection(base, l::Projection::Field(None, _)) =
                        &borrow.place.kind
                    else {
                        return Err("wire Vec activation requires an owned projected field".into());
                    };
                    let l::PlaceKind::Local(owner) = base.kind else {
                        return Err("wire Vec activation requires an owned product local".into());
                    };
                    if plan.is_some_and(|plan| plan.storage_locals.contains(&owner))
                        || !self.reservations.insert(ptr::from_ref(reservation))
                        || self.calls.insert(activation, &borrow.place).is_some()
                        || !self.locals.insert(loan)
                        || !self.checked_capacity.insert(activation)
                    {
                        return Err("wire Vec activation requires an unaliased product".into());
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    pub(crate) fn bind_direct(
        &mut self,
        site: &vectors::bounded_map::observations::Append<'body>,
    ) -> Result<()> {
        if !matches!(site.receiver.place.kind, l::PlaceKind::Local(owner) if owner != site.loan)
            || !matches!(site.receiver.kind, l::BorrowKind::TwoPhaseMut)
            || self.direct.is_some()
            || !self.reservations.insert(ptr::from_ref(site.reservation))
            || !self.locals.insert(site.loan)
            || self
                .calls
                .insert(ptr::from_ref(site.call), &site.receiver.place)
                .is_some()
        {
            return Err("direct traversal Vec activation inventory mismatch".into());
        }
        self.direct = Some(ptr::from_ref(site.call));
        Ok(())
    }

    pub(super) fn transfers(&self, operand: &l::Operand) -> bool {
        self.transfers.contains(&ptr::from_ref(operand))
    }

    pub(super) fn vacated_drop(&self, statement: &l::Statement) -> bool {
        self.vacated.contains(&ptr::from_ref(statement))
    }

    pub(super) fn local_ty(
        &self,
        records: &RecordContext<'_>,
        id: l::Id,
        ty: &l::Type,
    ) -> Result<c::Type> {
        if self
            .returned_owner
            .is_some_and(|owner| id == 0 || id == owner)
        {
            records.returned_ty(ty)
        } else {
            records.ty(ty)
        }
    }

    pub(crate) fn returned_call(&self, call: &l::CallStatement) -> bool {
        self.returned_cleanup.contains(&ptr::from_ref(call))
    }

    pub(crate) fn is_reservation(&self, statement: &l::Statement) -> bool {
        self.reservations.contains(&ptr::from_ref(statement))
    }

    pub(crate) fn field(&self, call: &l::CallStatement) -> Option<&'body l::Place> {
        self.calls.get(&ptr::from_ref(call)).copied()
    }

    pub(crate) fn is_loan_local(&self, local: l::Id) -> bool {
        self.locals.contains(&local)
    }
}

impl Lower<'_> {
    pub(super) fn vector_append_effect(
        &mut self,
        call: &l::CallStatement,
        env: &mut Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<bool> {
        let Some(place) = self.vector_appends.field(call) else {
            return Ok(false);
        };
        let [_, argument @ l::Operand::Move(element)] = call.call.args.as_slice() else {
            return Err("planned Vec activation requires a moved element".into());
        };
        let l::PlaceKind::Local(element) = element.kind else {
            return Err("planned Vec activation requires a local element".into());
        };
        if !self.option_drops.call_has_elidable_cleanup(call) {
            cleanup_free_call(call)?;
        }
        let site = ptr::from_ref(call);
        let checked_capacity = self.vector_appends.checked_capacity.contains(&site);
        let by_value = checked_capacity || self.vector_appends.direct == Some(site);
        if by_value {
            let vectors = &self.records.vectors;
            let checked = if self.vector_appends.returned_call(call) {
                vectors.validate_returned_push(call)?
            } else {
                vectors.validate_push_call(call)?
            };
            if !checked {
                return Err("by-value Vec call lost its checked source operation".into());
            }
        }
        self.check_unwind_storage(call)?;
        // The source plan protects the owner. The field is read at activation,
        // once the instructions that produced the element have run.
        let (item, item_type) = self.operand(argument, env, out)?;
        let (vector, vector_type) = if by_value {
            self.read_place(place, env, out)?
        } else {
            self.storage_read(place, env, out)?
                .ok_or("planned Vec activation lacks private storage")?
        };
        let c::Type::Vector(element_type) = vector_type else {
            return Err("planned Vec activation field is not a vector".into());
        };
        if item_type != element_type.ty() {
            return Err("planned Vec activation element type mismatch".into());
        }
        let operation = if checked_capacity {
            // Preserve the capacity failure at the original activation.
            // Neither an owned traversal nor a changing host array grants
            // an unchecked append at the representational limit.
            c::Operation::VectorAppendWithCapacityTrap {
                vector,
                value: item,
            }
        } else {
            c::Operation::VectorAppend {
                vector,
                value: item,
            }
        };
        let appended = self.push(operation, out);
        if by_value {
            self.write_place(place, appended, vector_type, env, out)?;
        } else if !self.storage_write(place, appended, vector_type, env, out)? {
            return Err("planned Vec activation lacks writable storage".into());
        }
        if !self.type_only {
            env.remove(&element);
        }
        let result = self.push(c::Operation::Literal(c::Value::Unit), out);
        self.write_place(&call.dest, result, c::Type::Unit, env, out)?;
        Ok(true)
    }
}
