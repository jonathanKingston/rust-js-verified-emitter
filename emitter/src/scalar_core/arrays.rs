//! Narrow local-array effects. No array/reference ABI or general alias mapping.
//! Parent lowering hooks consume checked plans alongside private record storage.
use super::{Env, Lower, Result};
use crate::{llbc as l, llbc_array_plan as plan};
use core_ir as c;
use std::collections::BTreeMap;
pub(super) struct State<'a> {
    pub plan: &'a plan::FunctionPlan,
    borrowed: BTreeMap<l::Id, (c::ValueId, plan::ArrayShape)>,
    reads: BTreeMap<l::Id, (c::ValueId, c::Type)>,
}
impl<'a> State<'a> {
    pub fn new(plan: &'a plan::FunctionPlan) -> Self {
        Self {
            plan,
            borrowed: BTreeMap::new(),
            reads: BTreeMap::new(),
        }
    }
}
fn local(place: &l::Place) -> Result<l::Id> {
    let l::PlaceKind::Local(id) = place.kind else {
        return Err("array effect requires a local".into());
    };
    Ok(id)
}
impl Lower<'_> {
    pub(super) fn array_effect(
        &mut self,
        statement: &l::Statement,
        env: &mut Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<bool> {
        let Some(mut state) = self.array_state.take() else {
            return Ok(false);
        };
        let result = self.array_effect_in(&mut state, statement, env, out);
        self.array_state = Some(state);
        result
    }
    fn array_effect_in(
        &mut self,
        state: &mut State<'_>,
        statement: &l::Statement,
        env: &mut Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<bool> {
        if !state.plan.owns_statement(statement) {
            return Ok(false);
        }
        match &statement.kind {
            l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => {
                state.borrowed.remove(id);
                state.reads.remove(id);
            }
            l::StatementKind::Borrowck(l::Borrowck::FakeRead(place)) => {
                let id = local(place)?;
                let shape = state.plan.arrays[&id];
                if !env.get(&id).is_some_and(|(_, ty)| *ty == shape.core()) {
                    return Err("uninitialized or mistyped array FakeRead".into());
                }
            }
            l::StatementKind::Assign(
                dest,
                l::Rvalue::Aggregate(l::Aggregate::Array(..), values),
            ) => {
                let id = local(dest)?;
                let shape = state.plan.arrays[&id];
                let operands = values
                    .iter()
                    .map(|operand| {
                        let (value, ty) = self.operand(operand, env, out)?;
                        if ty != c::Type::UInt(shape.element) {
                            return Err("array operand Core type mismatch".into());
                        }
                        Ok(value)
                    })
                    .collect::<Result<Vec<_>>>()?;
                let value = self.push(
                    c::Operation::Array {
                        element: shape.element,
                        values: operands,
                    },
                    out,
                );
                env.insert(id, (value, shape.core()));
            }
            l::StatementKind::Assign(dest, l::Rvalue::Ref(reference)) => {
                let borrow = local(dest)?;
                let id = local(&reference.place)?;
                let shape = state.plan.arrays[&id];
                let &(value, ty) = env.get(&id).ok_or("uninitialized borrowed array")?;
                if ty != shape.core() {
                    return Err("borrowed array Core shape mismatch".into());
                }
                state.borrowed.insert(borrow, (value, shape));
            }
            l::StatementKind::Call(call) => {
                let reference = local(&call.dest)?;
                let site = &state.plan.reads[&reference];
                let (array, shape) = state
                    .borrowed
                    .remove(&site.borrow)
                    .ok_or("uninitialized/consumed array loan")?;
                if shape != site.shape {
                    return Err("array loan Core shape mismatch".into());
                }
                let (index, ty) = self.operand(&call.call.args[1], env, out)?;
                if ty != c::Type::UInt(c::UInt::Usize) {
                    return Err("index Core type must be usize".into());
                }
                // Preserve the source panic point: check at the call, not at
                // later dereference/use, including when its result is unused.
                let value = self.push(c::Operation::ArrayGet { array, index }, out);
                state
                    .reads
                    .insert(reference, (value, c::Type::UInt(shape.element)));
            }
            l::StatementKind::Assign(dest, l::Rvalue::Use(l::Operand::Copy(place, _), _)) => {
                let l::PlaceKind::Projection(base, l::Projection::Deref) = &place.kind else {
                    return Err("expected checked read dereference".into());
                };
                let reference = local(base)?;
                let (value, ty) = state
                    .reads
                    .remove(&reference)
                    .ok_or("uninitialized/consumed scalar read loan")?;
                self.write_place(dest, value, ty, env, out)?;
            }
            _ => return Err("checked array plan/lowering disagreement".into()),
        }
        Ok(true)
    }
}
