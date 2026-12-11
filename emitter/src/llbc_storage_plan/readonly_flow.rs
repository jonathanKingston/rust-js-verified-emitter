//! A readonly body can branch and loop without a loan join when every
//! reference is inherited and normal execution cannot make or pass a loan.
use super::{Access, FunctionPlan, Shape, l, split::Scope};

pub(super) fn admits(scope: &Scope<'_>, function: &FunctionPlan) -> bool {
    let arity = function.parameters.len();
    scope.field_types.hosted
        && scope.offset == 0
        && function.parameters.iter().any(readonly)
        && scope
            .locals
            .iter()
            .all(|(id, ty)| value(ty) || ((1..=arity).contains(id) && readonly(ty)))
        && safe_block(scope.statements, scope, arity)
}

fn readonly(shape: &Shape) -> bool {
    matches!(
        shape,
        Shape::Reference {
            access: Access::Shared,
            ..
        } | Shape::SharedOptionalU32(_)
    )
}

fn value(shape: &Shape) -> bool {
    matches!(
        shape,
        Shape::Unit | Shape::Bool | Shape::U32 | Shape::OptionalU32
    )
}

fn safe_block(statements: &[l::Statement], scope: &Scope<'_>, arity: usize) -> bool {
    statements.iter().all(|statement| match &statement.kind {
        l::StatementKind::Assign(target, rvalue) => {
            matches!(target.kind, l::PlaceKind::Local(id) if scope.locals.get(&id).is_some_and(value))
                && !matches!(rvalue, l::Rvalue::Ref(_))
        }
        // Lowering still checks all original reads, markers, match and jump
        // edges, payload types, initializedness and return values, including
        // source statements outside the reachable Core CFG.
        l::StatementKind::StorageLive(id) => {
            (*id == 0 || *id > arity) && scope.locals.contains_key(id)
        }
        l::StatementKind::StorageDead(id) => scope.locals.contains_key(id),
        l::StatementKind::PlaceMention(_)
        | l::StatementKind::Borrowck(_)
        | l::StatementKind::Break(_)
        | l::StatementKind::Continue(_)
        | l::StatementKind::Return => true,
        l::StatementKind::Loop(body) => safe_block(&body.statements, scope, arity),
        l::StatementKind::Switch(switch) => switch
            .branches
            .iter()
            .all(|body| safe_block(&body.statements, scope, arity)),
        _ => false,
    })
}

/// A local scalar loop can observe inherited inputs but cannot change which
/// record, loan, or scalar input is live in the enclosing storage frame.
/// Core's CFG pass still validates all reads and computes definite assignment
/// within the loop, including loop-local temporaries and the exit edge.
pub(super) fn local_loop(
    body: &l::Block,
    scope: &Scope<'_>,
    initialized: &std::collections::BTreeSet<l::Id>,
    effects: Option<&super::readonly_loop_effects::Effects>,
) -> super::Result<()> {
    fn check(
        body: &l::Block,
        scope: &Scope<'_>,
        initialized: &std::collections::BTreeSet<l::Id>,
        depth: usize,
        effects: Option<&super::readonly_loop_effects::Effects>,
    ) -> super::Result<()> {
        let scalar = |id| {
            matches!(
                scope.locals.get(&id),
                Some(Shape::Bool | Shape::U32 | Shape::Usize)
            )
        };
        let option = |id| matches!(scope.locals.get(&id), Some(Shape::OptionalRecord(_)));
        for (position, statement) in body.statements.iter().enumerate() {
            if effects.is_some_and(|effects| effects.statements.contains(&position)) {
                continue;
            }
            match &statement.kind {
                l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id)
                    if !initialized.contains(id)
                        && (scalar(*id)
                            || option(*id)
                            || effects.is_some_and(|effects| effects.locals.contains(id))) => {}
                l::StatementKind::Assign(
                    target,
                    l::Rvalue::Use(l::Operand::Move(source), mode),
                ) if effects.is_some()
                    && mode == "Yes"
                    && matches!((&target.kind, &source.kind),
                            (l::PlaceKind::Local(to), l::PlaceKind::Local(from))
                                if to != from && option(*to) && scope.locals.get(to) == scope.locals.get(from)) =>
                    {}
                l::StatementKind::Assign(target, value)
                    if matches!(target.kind, l::PlaceKind::Local(id) if scalar(id))
                        && matches!(
                            value,
                            l::Rvalue::Use(..) | l::Rvalue::BinaryOp(..) | l::Rvalue::UnaryOp(..)
                        ) => {}
                l::StatementKind::Assign(target, _)
                    if !matches!(target.kind, l::PlaceKind::Local(_)) =>
                {
                    return Err("storage plan refuses drop/loop or unsupported effect".into());
                }
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(_)) => {}
                // The exact readonly-Option caller witness supplies the
                // retained statement identities before CFG lowering.
                l::StatementKind::PlaceMention(_)
                    if scope.inputs.iter().any(|id| {
                        matches!(scope.locals.get(id), Some(Shape::SharedOptionalU32(_)))
                    }) => {}
                l::StatementKind::Break(level) | l::StatementKind::Continue(level)
                    if *level < depth => {}
                l::StatementKind::Switch(switch) => {
                    match &switch.data.scrutinee {
                        l::Scrutinee::Value(_) => crate::scalar_core::validate_bool_switch(switch)?,
                        l::Scrutinee::Discriminant(place) => {
                            if !matches!(&place.kind, l::PlaceKind::Projection(base, l::Projection::Deref)
                                if matches!(base.kind, l::PlaceKind::Local(id)
                                    if scope.inputs.contains(&id)
                                        && matches!(scope.locals.get(&id), Some(Shape::SharedOptionalU32(_))))
                                    && matches!(scope.shape(base.ty.get()), Ok(Shape::SharedOptionalU32(_))))
                                || scope.shape(place.ty.get())? != Shape::OptionalU32
                            {
                                return Err("private storage loop requires a captured readonly scalar Option".into());
                            }
                        }
                    }
                    for arm in &switch.branches {
                        check(arm, scope, initialized, depth, None)?;
                    }
                }
                l::StatementKind::Loop(inner) => check(inner, scope, initialized, depth + 1, None)?,
                _ => return Err("private storage loop has an unchecked lifetime or effect".into()),
            }
        }
        Ok(())
    }
    check(body, scope, initialized, 1, effects)
}
