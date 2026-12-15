//! A scalar switch between closed borrows. No arm may acquire a loan, make
//! a call, or move a record. Only returning arms may retire non-scalar
//! storage, and only as a terminal epilogue. Check *all* arms before joining.
use super::*;
use l::StatementKind as S;

pub(super) fn check(
    scope: &split::Scope<'_>,
    layouts: &BTreeMap<l::Id, Vec<Shape>>,
    decls: &BTreeMap<l::Id, &l::Declaration>,
    plan: &mut FunctionPlan,
    switch: &l::Switch,
    initialized: &BTreeSet<l::Id>,
) -> Result<BTreeSet<l::Id>> {
    let l::Scrutinee::Value(subject) = &switch.data.scrutinee else {
        return Err("private scalar switch requires a value".into());
    };
    let subject_type = match operand(subject, scope, layouts, initialized)? {
        Shape::Bool => core_ir::Type::Bool,
        Shape::U32 => core_ir::Type::UInt(core_ir::UInt::U32),
        _ => return Err("private scalar switch requires u32 or bool".into()),
    };
    crate::scalar_core::validate_storage_switch(switch, subject_type)?;
    let mut common: Option<BTreeSet<l::Id>> = None;
    for arm in &switch.branches {
        let terminal = matches!(
            arm.statements.last().map(|s| &s.kind),
            Some(S::Return | S::Panic(_))
        );
        let mut epilogue = false;
        for statement in &arm.statements {
            if plan.panic_site(&statement.kind) {
                if !terminal || epilogue && !matches!(statement.kind, S::StorageDead(_)) {
                    return Err("invalid literal panic branch".into());
                }
                continue;
            }
            match &statement.kind {
                S::StorageDead(id)
                    if terminal
                        && !matches!(scope.locals.get(id), Some(Shape::Bool | Shape::U32)) =>
                {
                    epilogue = true;
                }
                S::StorageLive(id)
                    if !epilogue
                        && matches!(scope.locals.get(id), Some(Shape::Bool | Shape::U32)) => {}
                S::StorageDead(id)
                    if matches!(scope.locals.get(id), Some(Shape::Bool | Shape::U32)) => {}
                S::Assign(dest, l::Rvalue::Use(..) | l::Rvalue::BinaryOp(..))
                    if !epilogue
                        && matches!(
                            place(dest, scope, layouts)?.shape,
                            Shape::U32 | Shape::Bool
                        ) => {}
                S::Return => {}
                _ => return Err("private scalar branch refuses new loans or effects".into()),
            }
        }
        let state = inspect(
            &conditional::scoped(scope, arm, initialized.clone()),
            layouts,
            decls,
            plan,
            false,
            &projected_push::Catalog::default(),
        )?;
        if !terminal {
            if let Some(live) = &mut common {
                live.retain(|local| state.contains(local));
            } else {
                common = Some(state);
            }
        }
    }
    common.ok_or_else(|| "private scalar switch requires a continuing path".into())
}
