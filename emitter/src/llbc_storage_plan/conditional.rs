//! Branch-local readonly scopes. The existing straight-line passes still
//! validate each borrow, call and lifetime in an arm independently.
use super::*;

pub(super) fn candidate(scope: &split::Scope<'_>, function: &FunctionPlan) -> bool {
    scope.field_types.hosted
        && !scope.fallthrough
        && scope.offset == 0
        && function.parameters.iter().any(|shape| {
            matches!(
                shape,
                Shape::Reference {
                    access: Access::Shared,
                    ..
                }
            )
        })
        && !function.parameters.iter().any(|shape| {
            matches!(
                shape,
                Shape::Reference {
                    access: Access::Writable,
                    ..
                } | Shape::VectorReference { .. }
            )
        })
}

pub(super) fn arms<'a>(
    scope: &split::Scope<'a>,
    function: &FunctionPlan,
    switch: &'a l::Switch,
    outer: &BTreeSet<l::Id>,
) -> Result<Vec<split::Scope<'a>>> {
    crate::scalar_core::validate_bool_switch(switch)?;
    if !scope.inputs.is_subset(outer) {
        return Err("readonly conditional requires the original live formals".into());
    }
    switch
        .branches
        .iter()
        .map(|branch| {
            validate_temporaries(scope, function, branch, outer)?;
            Ok(split::Scope {
                statements: &branch.statements,
                offset: 0,
                fallthrough: true,
                locals: scope.locals.clone(),
                inputs: scope.inputs.clone(),
                field_types: scope.field_types,
            })
        })
        .collect()
}

fn validate_temporaries(
    scope: &split::Scope<'_>,
    function: &FunctionPlan,
    block: &l::Block,
    outer: &BTreeSet<l::Id>,
) -> Result<()> {
    let mut locals = BTreeSet::new();
    let local = |place: &l::Place, locals: &BTreeSet<_>| matches!(place.kind, l::PlaceKind::Local(id) if locals.contains(&id));
    for statement in &block.statements {
        match &statement.kind {
            l::StatementKind::StorageLive(id) => {
                if *id <= function.parameters.len() || outer.contains(id) || !locals.insert(*id) {
                    return Err("readonly conditional requires fresh arm-local temporaries".into());
                }
                if !matches!(
                    scope.locals.get(id),
                    Some(
                        Shape::Unit
                            | Shape::U32
                            | Shape::Bool
                            | Shape::Str
                            | Shape::Reference {
                                access: Access::Shared,
                                ..
                            }
                    )
                ) && !fresh_arm::owner(function, *id)
                {
                    return Err(
                        "readonly conditional does not yet admit an owned composite temporary"
                            .into(),
                    );
                }
            }
            l::StatementKind::StorageDead(id) if locals.remove(id) => {}
            l::StatementKind::Assign(dest, value)
                if local(dest, &locals)
                    && !matches!(value, l::Rvalue::Ref(borrow)
                        if !matches!(borrow.kind, l::BorrowKind::Shared)) => {}
            l::StatementKind::Borrowck(l::Borrowck::FakeRead(_)) => {}
            l::StatementKind::Call(call) if local(&call.dest, &locals) => {
                if fresh_arm::consumer(function, call).is_none() {
                    crate::scalar_core::cleanup_free_call(call)?;
                }
            }
            l::StatementKind::Drop { place, .. }
                if local(place, &locals) && fresh_arm::is_drop(function, place) => {}
            _ => return Err("readonly conditional refuses a non-local effect or exit".into()),
        }
    }
    if !locals.is_empty() {
        return Err("readonly conditional arm temporaries must retire before the join".into());
    }
    Ok(())
}
