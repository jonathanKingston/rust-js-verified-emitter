//! Source identities for the branch-local owned host handoff.
use super::*;
use crate::scalar_core::fresh_host_records::Witness;

fn local(place: &l::Place) -> Option<l::Id> {
    match place.kind {
        l::PlaceKind::Local(id) => Some(id),
        _ => None,
    }
}

fn target(call: &l::CallStatement) -> l::Id {
    let l::Function::Regular(reference) = &call.call.func;
    let l::FunctionKind::Fun(target) = reference.kind;
    target
}

pub(super) fn owner(plan: &FunctionPlan, local: l::Id) -> bool {
    plan.fresh_host_records
        .iter()
        .any(|witness| witness.owner == local)
}

pub(super) fn producer(plan: &FunctionPlan, call: &l::CallStatement) -> bool {
    plan.fresh_host_records
        .iter()
        .any(|witness| witness.producer == target(call) && local(&call.dest) == Some(witness.owner))
}

pub(super) fn consumer<'a>(plan: &'a FunctionPlan, call: &l::CallStatement) -> Option<&'a Witness> {
    let [_, l::Operand::Move(argument)] = call.call.args.as_slice() else {
        return None;
    };
    plan.fresh_host_records
        .iter()
        .find(|witness| target(call) == witness.host && local(argument) == Some(witness.forwarded))
}

pub(super) fn is_loan(plan: &FunctionPlan, destination: &l::Place) -> bool {
    local(destination).is_some_and(|id| {
        plan.fresh_host_records
            .iter()
            .any(|witness| witness.loan == id || witness.forwarded == id)
    })
}

pub(super) fn is_drop(plan: &FunctionPlan, place: &l::Place) -> bool {
    local(place).is_some_and(|id| owner(plan, id))
}
