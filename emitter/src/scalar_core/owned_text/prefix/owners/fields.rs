//! Only a direct, private field of a live product can feed this strip.
//! The derived text must reach a single owned-result consumer in the
//! successful arm. Retaining the product for a different field never
//! permits reading the moved field again.
use super::*;
use crate::scalar_core::owned_text::prefix::plan::Origin;
use crate::scalar_core::{
    local_place_occurrences, optional_records, owned_text::view, promoted_str, text_calls,
};
const LOAN: &str = "borrowed strip requires one scoped content use before owner release";

impl Scope<'_, '_> {
    pub(super) fn disjoint(&self, id: l::Id, field: usize) -> Result<bool> {
        // Count the original projected place everywhere, including on other
        // paths. Any second use, through a loan, read or move, is refused.
        fn mentions(v: &Value, id: l::Id, field: usize) -> usize {
            match v {
                Value::Object(o) => {
                    let here = o.get("Projection").is_some_and(|p| {
                        p[0]["kind"]["Local"] == id && p[1] == json!({"Field":[null,field]})
                    });
                    usize::from(here) + o.values().map(|v| mentions(v, id, field)).sum::<usize>()
                }
                Value::Array(a) => a.iter().map(|v| mentions(v, id, field)).sum(),
                _ => 0,
            }
        }
        Ok(mentions(&self.raw["body"], id, field) == 1)
    }

    pub(super) fn tail(
        &self,
        origin: Origin,
        call: &l::CallStatement,
        rest: &[l::Statement],
        slots: &[Slot],
        owners: &mut Owners,
    ) -> Result<()> {
        if origin.owner <= self.args
            || !slots.iter().any(|s| s.id == origin.owner && s.live)
            || local_place_occurrences(self.raw, origin.subject) != 3
        {
            return Err(LOAN.into());
        }
        let l::Type::Adt(option) = call.dest.ty.get() else {
            return Err(LOAN.into());
        };
        let Some(l::StatementKind::Switch(s)) = rest
            .iter()
            .map(|s| &s.kind)
            .find(|k| !matches!(k,l::StatementKind::StorageDead(id) if *id!=origin.owner))
        else {
            return Err(LOAN.into());
        };
        let (_, yes) = optional_records::optional_arms(s, option)?;
        let [start, binding, rest @ ..] = s.branches[yes].statements.as_slice() else {
            return Err(LOAN.into());
        };
        let l::StatementKind::StorageLive(first) = start.kind else {
            return Err(LOAN.into());
        };
        let l::StatementKind::Assign(dest, l::Rvalue::Use(value, _)) = &binding.kind else {
            return Err(LOAN.into());
        };
        if first <= self.args
            || !matches!(dest.kind,l::PlaceKind::Local(n) if n==first)
            || self.plan.projection(value) != self.plan.payload(origin.subject).map(|p| (p, None))
        {
            return Err(LOAN.into());
        }
        // The expression can construct independent fields before it copies
        // the remaining text. A branch or intervening call ends this scope.
        let mut current = first;
        let mut count = 1;
        for row in rest {
            match &row.kind {
                l::StatementKind::StorageDead(n) | l::StatementKind::StorageLive(n)
                    if *n == origin.owner || *n == current =>
                {
                    return Err(LOAN.into());
                }
                l::StatementKind::Drop { place, .. } if matches!(place.kind,l::PlaceKind::Local(n) if n==origin.owner) =>
                {
                    return Err(LOAN.into());
                }
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(p)) if matches!(p.kind,l::PlaceKind::Local(n) if n==current) => {
                    count += 1
                }
                l::StatementKind::Assign(p, v) => {
                    let l::PlaceKind::Local(next) = p.kind else {
                        return Err(LOAN.into());
                    };
                    if next == origin.owner || next == current {
                        return Err(LOAN.into());
                    }
                    let (from, uses) = match v {
                        l::Rvalue::Use(l::Operand::Copy(base, _), mode) if mode == "Yes" => {
                            (base, 1)
                        }
                        l::Rvalue::Ref(b) if promoted_str::is_str(b.place.ty.get()) => {
                            (promoted_str::reborrow(b)?, 2)
                        }
                        _ => continue,
                    };
                    if matches!(from.kind,l::PlaceKind::Local(n) if n==current) {
                        if next <= self.args
                            || !promoted_str::shared_ref(p.ty.get())
                            || local_place_occurrences(self.raw, current) != count + uses
                        {
                            return Err(LOAN.into());
                        }
                        current = next;
                        count = 1;
                    }
                }
                l::StatementKind::Call(use_) => {
                    let [l::Operand::Move(p)] = use_.call.args.as_slice() else {
                        return Err(LOAN.into());
                    };
                    if !matches!(p.kind,l::PlaceKind::Local(n) if n==current)
                        || local_place_occurrences(self.raw, current) != count + 1
                        || !promoted_str::shared_ref(p.ty.get())
                        || !matches!(use_.dest.kind,l::PlaceKind::Local(n) if n!=origin.owner)
                        || !(self.records.owned_text.validate_from_str_call(use_, true)?
                            || text_calls::call(use_, self.records, true, Some(self.bound))?
                                .is_some()
                            || self.records.owned_text.validate_str_method(use_, true)?
                                == Some(view::method::Method::IsEmpty))
                    {
                        return Err(LOAN.into());
                    }
                    if self.records.owned_text.validate_str_method(use_, true)?
                        == Some(view::method::Method::IsEmpty)
                    {
                        let l::Function::Regular(target) = &use_.call.func;
                        if !wire_views::body_region(&target.generics["regions"][0], self.bound)
                            || !owners.tail_tests.insert(ptr::from_ref(use_))
                        {
                            return Err(LOAN.into());
                        }
                    }
                    return Ok(());
                }
                l::StatementKind::StorageLive(_)
                | l::StatementKind::StorageDead(_)
                | l::StatementKind::Drop { .. } => {}
                _ => return Err(LOAN.into()),
            }
        }
        Err(LOAN.into())
    }
}
