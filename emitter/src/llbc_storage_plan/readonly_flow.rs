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
