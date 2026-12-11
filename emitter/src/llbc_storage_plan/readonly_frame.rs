//! Validate scoped readonly record loans across ordinary LLBC control flow.
//! The Core CFG checks values and joins. Each prepared loan must be consumed
//! before the next checked call, branch, or back edge.
use super::*;
use crate::scalar_core::{cleanup_free_call, literal_panic, promoted_str};

pub(super) fn check(
    scope: &split::Scope<'_>,
    layouts: &BTreeMap<l::Id, Vec<Shape>>,
    declarations: &BTreeMap<l::Id, &l::Declaration>,
    plan: &mut FunctionPlan,
    declaration: &l::Declaration,
    panic: &literal_panic::Plan,
) -> Result<()> {
    let bound = declaration.body["Structured"]["bound_body_regions"]
        .as_u64()
        .ok_or("readonly frame requires its original body regions")?;
    let mut frame = Frame {
        scope,
        layouts,
        declarations,
        plan,
        bound,
        panic,
    };
    frame.walk(scope.statements)
}

#[derive(Clone, Copy)]
struct Loan {
    parent: Option<l::Id>,
    origin: l::Id,
}

struct Frame<'a, 'source> {
    scope: &'a split::Scope<'source>,
    layouts: &'a BTreeMap<l::Id, Vec<Shape>>,
    declarations: &'a BTreeMap<l::Id, &'source l::Declaration>,
    plan: &'a mut FunctionPlan,
    bound: u64,
    panic: &'a literal_panic::Plan,
}

fn local(place: &l::Place) -> Option<l::Id> {
    match place.kind {
        l::PlaceKind::Local(id) => Some(id),
        _ => None,
    }
}

impl Frame<'_, '_> {
    fn walk(&mut self, statements: &[l::Statement]) -> Result<()> {
        let mut loans: BTreeMap<l::Id, Loan> = BTreeMap::new();
        let mut text = BTreeSet::new();
        let mut retired = BTreeSet::new();
        let mut string_receiver = None;
        for statement in statements {
            if let Some(receiver) = string_receiver.take() {
                let l::StatementKind::Call(call) = &statement.kind else {
                    return Err("readonly String loan must reach its adjacent checked view".into());
                };
                let Some(records) = self.scope.field_types.context else {
                    return Err("readonly String view requires checked source intrinsics".into());
                };
                if !records.owned_text.validate_as_str_call(call, false)?
                    || !matches!(call.call.args.as_slice(), [l::Operand::Move(argument)]
                        if local(argument) == Some(receiver))
                {
                    return Err(
                        "readonly String loan requires its exact String::as_str call".into(),
                    );
                }
                continue;
            }
            let retired_place = |place: &l::Place| retired.contains(&reservation::root(place));
            match &statement.kind {
                l::StatementKind::Assign(target, value)
                    if retired_place(target) || reservation::read_places(value).into_iter().any(retired_place) =>
                {
                    return Err("readonly frame cannot reuse an already consumed loan".into());
                }
                l::StatementKind::Call(call) if retired_place(&call.dest) || call.call.args.iter().any(|arg| {
                    matches!(arg, l::Operand::Move(place) | l::Operand::Copy(place, _) if retired_place(place))
                }) => return Err("readonly frame cannot pass an already consumed loan".into()),
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(place)) if retired_place(place) => {
                    return Err("readonly frame cannot observe an already consumed loan".into());
                }
                l::StatementKind::StorageLive(id) if retired.contains(id) => {
                    return Err("readonly frame must end its consumed loan before reuse".into());
                }
                l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => {
                    if matches!(statement.kind, l::StatementKind::StorageDead(_)) {
                        retired.remove(id);
                    }
                    if loans.contains_key(id) || loans.values().any(|loan| loan.origin == *id) {
                        return Err("readonly frame closes a live loan before its call".into());
                    }
                    text.remove(id);
                }
                l::StatementKind::Assign(target, l::Rvalue::Ref(borrow))
                    if promoted_str::is_str(borrow.place.ty.get()) =>
                {
                    let id = local(target).ok_or("readonly text needs a local destination")?;
                    let static_text = matches!(borrow.place.kind, l::PlaceKind::Global(_))
                        || local(promoted_str::reborrow(borrow)?)
                            .is_some_and(|base| text.contains(&base));
                    text.remove(&id);
                    if static_text {
                        text.insert(id);
                    }
                }
                l::StatementKind::Assign(target, l::Rvalue::Ref(borrow))
                    if matches!(
                        self.scope.shape(target.ty.get()),
                        Ok(Shape::SharedString(_))
                    ) =>
                {
                    let receiver = local(target).ok_or("readonly String loan requires a local")?;
                    let source = place(&borrow.place, self.scope, self.layouts)?;
                    let inherited = source
                        .local
                        .checked_sub(1)
                        .and_then(|parameter| self.plan.parameters.get(parameter));
                    let (Some(Shape::Reference { record, access: Access::Shared, .. }), [field]) =
                        (inherited, source.fields.as_slice())
                    else {
                        return Err("readonly String view requires one field of an inherited shared record".into());
                    };
                    if !loans.is_empty()
                        || !matches!(borrow.kind, l::BorrowKind::Shared)
                        || !source.dereference
                        || source.shape != Shape::String
                        || self.plan.readonly_field_owner.is_some()
                    {
                        return Err("readonly String view requires one field of an inherited shared record".into());
                    }
                    validate_unit_metadata(borrow)?;
                    self.plan.readonly_field_owner = Some(StableOwner {
                        parameter: source.local,
                        record: *record,
                        field: *field,
                    });
                    string_receiver = Some(receiver);
                }
                l::StatementKind::Assign(target, l::Rvalue::Ref(borrow)) => {
                    let (id, loan) = self.loan(target, borrow, &loans)?;
                    loans.insert(id, loan);
                }
                l::StatementKind::Assign(target, value) => {
                    let id = local(target).ok_or("readonly frame forbids a projected write")?;
                    text.remove(&id);
                    if !loans.is_empty()
                        && (!matches!(value, l::Rvalue::Use(..))
                            || !matches!(
                                self.scope.locals.get(&id),
                                Some(Shape::U32 | Shape::Bool | Shape::Usize)
                            )
                            || loans.contains_key(&id)
                            || loans.values().any(|loan| loan.origin == id))
                    {
                        return Err(
                            "readonly frame cannot change storage during loan preparation".into(),
                        );
                    }
                }
                l::StatementKind::Call(call) if loans.is_empty() && self.panic.constructor(call) => {}
                l::StatementKind::Panic(panic) if loans.is_empty() && retired.is_empty() && self.panic.panic(panic) => {}
                l::StatementKind::Call(call) => {
                    self.checked_call(call, &loans, &text)?;
                    retired.extend(loans.keys().copied());
                    loans.clear();
                }
                l::StatementKind::Switch(switch) if loans.is_empty() && retired.is_empty() => {
                    for arm in &switch.branches {
                        self.walk(&arm.statements)?;
                    }
                    text.clear();
                }
                l::StatementKind::Loop(body) if loans.is_empty() && retired.is_empty() => {
                    self.walk(&body.statements)?;
                    text.clear();
                }
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(_)) => {}
                l::StatementKind::PlaceMention(_)
                | l::StatementKind::Break(_)
                | l::StatementKind::Continue(_)
                | l::StatementKind::Return
                    if loans.is_empty() && retired.is_empty() => {}
                _ => return Err("readonly frame has an unchecked effect or escaping loan".into()),
            }
        }
        if !loans.is_empty() || !retired.is_empty() || string_receiver.is_some() {
            return Err("readonly frame loan has no consuming call".into());
        }
        Ok(())
    }

    fn loan(
        &mut self,
        target: &l::Place,
        borrow: &l::Borrow,
        loans: &BTreeMap<l::Id, Loan>,
    ) -> Result<(l::Id, Loan)> {
        let id = local(target).ok_or("readonly frame requires a local loan")?;
        if id <= self.plan.parameters.len()
            || loans.contains_key(&id)
            || !matches!(borrow.kind, l::BorrowKind::Shared)
        {
            return Err("readonly frame requires a fresh shared loan".into());
        }
        validate_unit_metadata(borrow)?;
        let source = place(&borrow.place, self.scope, self.layouts)?;
        let destination = place(target, self.scope, self.layouts)?;
        if !matches!((source.shape, destination.shape),
            (Shape::Record(record), Shape::Reference { record: expected, access: Access::Shared, .. })
                if record == expected)
        {
            return Err("readonly frame borrow disagrees with its nominal referent".into());
        }
        let origin = if source.dereference {
            let inherited = self.plan.parameters.get(source.local.saturating_sub(1));
            if let Some(parent) = loans.get(&source.local) {
                Loan {
                    parent: Some(source.local),
                    origin: parent.origin,
                }
            } else if source.local != 0
                && matches!(
                    inherited,
                    Some(Shape::Reference {
                        access: Access::Shared,
                        ..
                    })
                )
            {
                Loan {
                    parent: None,
                    origin: source.local,
                }
            } else {
                return Err("readonly reborrow has no live shared origin".into());
            }
        } else {
            if !source.fields.is_empty() || source.local == 0 {
                return Err("readonly frame requires a whole by-value record".into());
            }
            self.plan.readonly_payloads.insert(source.local);
            Loan {
                parent: None,
                origin: source.local,
            }
        };
        Ok((id, origin))
    }

    fn checked_call(
        &mut self,
        call: &l::CallStatement,
        loans: &BTreeMap<l::Id, Loan>,
        text: &BTreeSet<l::Id>,
    ) -> Result<()> {
        let l::Function::Regular(target) = &call.call.func;
        let l::FunctionKind::Fun(id) = target.kind;
        let declaration = self
            .declarations
            .get(&id)
            .ok_or("readonly frame has an unresolved call")?;
        let (inputs, result) = signature_with(declaration, self.scope.field_types)?;
        let destination = place(&call.dest, self.scope, self.layouts)?;
        let regions = target
            .generics
            .get("regions")
            .ok_or("readonly frame call is missing regions")?;
        if call.call.safety != "Inherit"
            || inputs.len() != call.call.args.len()
            || destination.dereference
            || !destination.fields.is_empty()
            || destination.shape != result
            || matches!(
                result,
                Shape::Reference { .. } | Shape::SharedOptionalU32(_) | Shape::SharedString(_)
            )
            || regions.len() != declaration.generics.get("regions").map_or(0, Vec::len)
            || regions.iter().any(|region| {
                region.as_object().is_none_or(|o| o.len() != 1)
                    || region["Body"]
                        .as_u64()
                        .is_none_or(|value| value >= self.bound)
            })
        {
            return Err("readonly frame call has an unsupported signature or region".into());
        }
        empty_except_regions(&target.generics)?;
        cleanup_free_call(call)?;
        let host = self
            .scope
            .field_types
            .readonly_hosts
            .and_then(|leaves| leaves.get(&id));
        if let Some(argument) = host.and_then(|leaf| leaf.static_text_argument)
            && !matches!(call.call.args.get(argument), Some(l::Operand::Move(place))
                if local(place).is_some_and(|id| text.contains(&id)))
        {
            return Err("readonly frame host requires a checked promoted text argument".into());
        }
        let mut consumed = BTreeSet::new();
        let mut covered = BTreeSet::new();
        for (argument, input) in call.call.args.iter().zip(inputs) {
            if let Shape::Reference {
                access: Access::Shared,
                ..
            } = input
            {
                let l::Operand::Move(place) = argument else {
                    return Err("readonly frame call requires an explicit loan move".into());
                };
                let mut leaf =
                    local(place).ok_or("readonly frame requires a direct loan argument")?;
                if !compatible(&self.scope.shape(place.ty.get())?, &input) || !consumed.insert(leaf)
                {
                    return Err("readonly frame loan argument mismatch".into());
                }
                loop {
                    let loan = loans
                        .get(&leaf)
                        .ok_or("readonly frame call has no live loan")?;
                    covered.insert(leaf);
                    let Some(parent) = loan.parent else {
                        break;
                    };
                    leaf = parent;
                }
            } else if matches!(
                input,
                Shape::Reference { .. } | Shape::SharedOptionalU32(_) | Shape::SharedString(_)
            ) {
                return Err("readonly frame call refuses a writable or uncaptured argument".into());
            }
        }
        if covered.len() != loans.len() {
            return Err("readonly frame call must consume every prepared loan".into());
        }
        let primitive_host = self
            .scope
            .field_types
            .context
            .is_some_and(|records| records.host_regions.contains_key(&id));
        if host.is_none() && !primitive_host {
            if !declaration.item_meta.is_local
                || declaration.item_meta.is_extern
                || declaration.src != "Normal"
            {
                return Err(
                    "readonly frame call requires a closed local function or checked host leaf"
                        .into(),
                );
            }
            self.plan.callees.insert(id);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
