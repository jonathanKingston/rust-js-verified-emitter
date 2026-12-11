//! Bind checked projected append sites to this typed LLBC body.
use super::*;
use crate::llbc_storage_plan::FunctionPlan;
use std::ptr;

#[derive(Default)]
pub(crate) struct Sites<'body> {
    reservations: BTreeSet<*const l::Statement>,
    calls: BTreeMap<*const l::CallStatement, &'body l::Place>,
    locals: BTreeSet<l::Id>,
}

impl<'body> Sites<'body> {
    pub(crate) fn bind(body: &'body l::Block, plan: Option<&FunctionPlan>) -> Result<Self> {
        let mut sites = Self::default();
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
        Ok(sites)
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
        self.check_unwind_storage(call)?;
        // The source plan protects the owner. The field is read at activation,
        // once the instructions that produced the element have run.
        let (item, item_type) = self.operand(argument, env, out)?;
        let (vector, vector_type) = self
            .storage_read(place, env, out)?
            .ok_or("planned Vec activation lacks private storage")?;
        let c::Type::Vector(element_type) = vector_type else {
            return Err("planned Vec activation field is not a vector".into());
        };
        if item_type != element_type.ty() {
            return Err("planned Vec activation element type mismatch".into());
        }
        let appended = self.push(
            c::Operation::VectorAppend {
                vector,
                value: item,
            },
            out,
        );
        if !self.storage_write(place, appended, vector_type, env, out)? {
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
