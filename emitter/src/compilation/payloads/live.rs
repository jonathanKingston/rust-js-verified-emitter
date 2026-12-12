//! Second, private specialization of the checked LLBC flow. Never export
//! a WireRecord, or pack one into a Core owned record. Only the public JS
//! wrapper may pass a checked argument identity to these kernels.
use super::*;

#[cfg(test)]
mod tests;
use backend_js::payloads::{
    self,
    live::{Observation, Views},
};

pub struct LiveUnit {
    unit: Unit,
    plan: Plan,
}

pub fn compile_live(input: &[u8], manifest: &[u8]) -> Result<LiveUnit> {
    let mut plan = Plan::default();
    let unit = compile_using(input, manifest, Some(&mut plan))?;
    Ok(LiveUnit { unit, plan })
}

impl LiveUnit {
    pub fn declarations(&self) -> Result<String> {
        self.unit.declarations()
    }

    pub fn emit(&self) -> Result<String> {
        let views = Views {
            roots: &self.plan.roots,
            operations: &self.plan.effects,
        };
        let module = payloads::lower_live(&self.unit.core, &self.unit.sums, views)
            .map_err(|e| e.to_string())?;
        Ok(module.source().to_owned())
    }
}

#[derive(Default)]
pub(super) struct Plan {
    offset: usize,
    roots: BTreeMap<usize, c::FunctionId>,
    // One specialization per original function. A mixed call containing
    // owned and borrowed records must still satisfy the exact Core signature.
    queue: Vec<usize>,
    effects: Vec<Observation>,
}

impl Plan {
    pub(super) fn exported(&self, function: c::FunctionId) -> bool {
        self.roots.contains_key(&function.0)
    }

    pub(super) fn register(&mut self, function: c::FunctionId) -> Result<c::FunctionId> {
        if function.0 >= self.offset {
            return Err("unknown live payload target".into());
        }
        let index = self
            .queue
            .iter()
            .position(|f| *f == function.0)
            .unwrap_or_else(|| {
                self.queue.push(function.0);
                self.queue.len() - 1
            });
        if self.queue.len() > 128 {
            return Err("live payload function budget".into());
        }
        Ok(c::FunctionId(self.offset + index))
    }

    pub(super) fn operation(&mut self, op: Observation, arguments: Vec<Id>) -> Op {
        let index = self
            .effects
            .iter()
            .position(|v| *v == op)
            .unwrap_or_else(|| {
                self.effects.push(op);
                self.effects.len() - 1
            });
        Op::HostCall {
            capability: c::HostCapabilityId(index),
            arguments,
        }
    }

    pub(super) fn extend(
        &mut self,
        ctx: &mut Context,
        functions: &mut Vec<c::Function>,
        exports: &[c::Export],
    ) -> Result<Vec<c::HostCapability>> {
        self.offset = functions.len();
        let original_layouts = ctx.records.len();
        let original_queue = ctx.queue.len();
        for export in exports {
            let root = export.function;
            if functions[root.0]
                .parameters
                .iter()
                .any(|ty| matches!(ty, Type::Record(_)))
            {
                let private = self.register(root)?;
                self.roots.insert(root.0, private);
            }
        }
        while let Some(&original) = self.queue.get(functions.len() - self.offset) {
            let Some(&Work::Source(id)) = ctx.queue.get(original) else {
                return Err("live payload requires a source function".into());
            };
            let declaration = ctx.function(id)?;
            let f = flow::lower(ctx, declaration, Some(self))
                .map_err(|e| format!("live payload function {id}: {e}"))?;
            if ctx.records.len() != original_layouts || ctx.queue.len() != original_queue {
                return Err("live payload specialization changed source admission".into());
            }
            functions.push(f);
        }
        self.effects
            .iter()
            .enumerate()
            .map(|(i, op)| {
                op.contract(i, &ctx.records, &ctx.sums)
                    .map_err(|e| e.to_string())
            })
            .collect()
    }
}
