//! Assemble the original owned mount caller over independently checked pieces.
//! The existing Aeneas registry supplies its checked route and render bodies.
use crate::{
    aeneas_drain::{DrainArtifacts, FunctionalReplay},
    aeneas_restore_prefix::{self, Artifacts, CheckedRestorePrefix},
    compilation::{
        HostTargets,
        aeneas_live::{self, CheckedFragments, Registry, SelectedExport},
    },
};
use core_ir as c;
use serde::Deserialize;

mod first_render;
pub mod scoped;

#[derive(Clone, Copy)]
pub struct Replay<'a> {
    pub witness: &'a [u8],
    /// Bytes independently derived by the compiler-owned source replay.
    pub trusted: &'a [u8],
}

pub struct CheckedMountCaller {
    plan: Plan,
    storage: CheckedRestorePrefix,
    fragments: CheckedFragments,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Plan {
    format: String,
    artifacts: Artifacts,
    mount: String,
    app: String,
    model: String,
    element: String,
    listener: String,
    route: String,
    install: String,
    apply: String,
    required: String,
    focus: String,
    focus_selector: String,
    root_selector: String,
}

/// Require independently replayed witnesses over the same retained source.
/// Admission of the caller's functional registry remains the driver's responsibility.
pub fn prepare(
    caller: Replay<'_>,
    storage: Replay<'_>,
    listeners: Replay<'_>,
    drain: DrainArtifacts<'_>,
    drain_replay: FunctionalReplay<'_>,
) -> Result<CheckedMountCaller, String> {
    if caller.witness != caller.trusted {
        return Err("Aeneas mount caller requires the exact trusted replay".into());
    }
    let plan: Plan = serde_json::from_slice(caller.witness).map_err(|e| e.to_string())?;
    let files = drain.source;
    if plan.format != "aeneas-mount-caller-v1" || !plan.artifacts.matches(files) {
        return Err("Aeneas mount caller source artifacts differ".into());
    }
    let storage = aeneas_restore_prefix::prepare(storage.witness, storage.trusted, files)?;
    let fragments =
        aeneas_live::prepare(drain, drain_replay, listeners.witness, listeners.trusted)?;
    if storage.declaration() != plan.mount
        || fragments.mount_declaration() != plan.mount
        || fragments.mount_app_nominal() != plan.app
        || fragments.selectors() != (plan.focus_selector.as_str(), plan.root_selector.as_str())
    {
        return Err("Aeneas mount caller differs from the checked registration tail".into());
    }
    Ok(CheckedMountCaller {
        plan,
        storage,
        fragments,
    })
}

impl CheckedMountCaller {
    pub fn assemble(
        &self,
        mut registry: Registry<'_>,
        selected: &[SelectedExport<'_>],
    ) -> Result<(c::CompilationUnit, HostTargets), String> {
        let roles = MountRoles::resolve(&self.plan, &registry)?;
        let storage = self.storage.append_to(&mut registry)?;
        let storage_body = &registry.program.functions[storage.0];
        if !storage_body.parameters.is_empty()
            || storage_body.result != c::Type::Record(roles.model)
        {
            return Err("Aeneas mount storage returns a different nominal Model".into());
        }
        self.fragments.assemble(registry, selected, |tail| {
            Ok(roles.lower(storage, tail, &self.plan))
        })
    }
}

struct MountRoles {
    model: c::RecordId,
    app: c::RecordId,
    listener: c::RecordId,
    route: c::FunctionId,
    install: c::FunctionId,
    apply: c::FunctionId,
    required: c::FunctionId,
    focus: c::FunctionId,
}

impl MountRoles {
    fn resolve(plan: &Plan, registry: &Registry<'_>) -> Result<Self, String> {
        let record = |name: &str| {
            registry
                .record_ids
                .get(name)
                .copied()
                .filter(|id| registry.program.records.get(id.0).is_some())
                .ok_or("Aeneas mount caller is missing an original nominal record")
        };
        let model = record(&plan.model)?;
        let app = record(&plan.app)?;
        let listener = record(&plan.listener)?;
        let element = record(&plan.element)?;
        let shape = &registry.program.records[app.0].fields;
        if shape.len() != 3
            || shape[0].name != "model"
            || shape[0].ty != c::Type::Record(model)
            || shape[1].name != "editing"
            || shape[1].ty != c::Type::Option(c::OptionPayload::UInt(c::UInt::U32))
            || shape[2].name != "listeners"
            || shape[2].ty != c::Type::Vector(c::VectorElement::Record(listener))
        {
            return Err("Aeneas mount caller App layout differs from its original fields".into());
        }
        let call = |name: &str, inputs: &[c::Type], output: c::Type| {
            let id = *registry
                .declarations
                .get(name)
                .ok_or("missing checked Aeneas mount helper")?;
            let function = registry
                .program
                .functions
                .get(id.0)
                .ok_or("unknown Aeneas mount helper")?;
            if function.parameters != inputs || function.result != output {
                return Err("Aeneas mount helper signature differs from its source role");
            }
            Ok(id)
        };
        Ok(Self {
            model,
            app,
            listener,
            route: call(
                &plan.route,
                &[c::Type::Record(model)],
                c::Type::Record(model),
            )?,
            install: call(&plan.install, &[], c::Type::Unit)?,
            apply: call(
                &plan.apply,
                &[c::Type::Record(app), c::Type::Bool],
                c::Type::Unit,
            )?,
            required: call(&plan.required, &[c::Type::Str], c::Type::Record(element))?,
            focus: call(&plan.focus, &[c::Type::Record(element)], c::Type::Unit)?,
        })
    }

    fn lower(&self, storage: c::FunctionId, tail: c::FunctionId, plan: &Plan) -> c::Function {
        use c::Operation as Op;
        let mut instructions = Vec::new();
        let mut emit = |operation| {
            let result = c::ValueId(instructions.len());
            instructions.push(c::Instruction { result, operation });
            result
        };
        let call = |function, arguments| Op::Call {
            function,
            arguments,
        };
        let model = emit(call(storage, vec![]));
        let routed = emit(call(self.route, vec![model]));
        emit(call(self.install, vec![]));
        let editing = emit(Op::OptionNone(c::OptionPayload::UInt(c::UInt::U32)));
        let listeners = emit(Op::VectorEmpty(c::VectorElement::Record(self.listener)));
        let initial = emit(Op::Record {
            record: self.app,
            fields: vec![routed, editing, listeners],
        });
        let save = emit(Op::Literal(c::Value::Bool(false)));
        emit(call(self.apply, vec![initial, save]));
        let focus_selector = emit(Op::Literal(c::Value::Str(
            plan.focus_selector.as_str().into(),
        )));
        let input = emit(call(self.required, vec![focus_selector]));
        emit(call(self.focus, vec![input]));
        let root_selector = emit(Op::Literal(c::Value::Str(
            plan.root_selector.as_str().into(),
        )));
        let target = emit(call(self.required, vec![root_selector]));
        let result = emit(call(tail, vec![routed, target]));
        c::Function {
            parameters: vec![],
            result: c::Type::Record(self.app),
            blocks: vec![c::Block {
                parameters: vec![],
                instructions,
                terminator: c::Terminator::Return(result),
            }],
        }
    }
}

#[cfg(test)]
mod tests;
