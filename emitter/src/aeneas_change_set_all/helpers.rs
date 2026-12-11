//! Relocate the certified ordinary Change helpers into the live registry.
use super::{CheckedChangeSetAll, Replay};
use crate::{
    aeneas_core,
    aeneas_drain::SourceFiles,
    compilation::{
        HostMapping,
        aeneas_live::{Registry, resolve_ordinary_host},
    },
};
use core_ir as c;

const HELPERS: &str = "Aeneas Change helpers differ from their checked source and import roles";
pub(crate) const EVENT: &str = "TodoMvcModel.js_dom.Event";
pub(crate) const ELEMENT: &str = "TodoMvcModel.js_dom.Element";

pub(crate) struct BoundHelpers {
    pub(crate) matches: c::FunctionId,
    pub(crate) target: c::FunctionId,
    pub(crate) event: c::FunctionId,
    pub(crate) closest: c::FunctionId,
    pub(crate) checked: c::HostCapabilityId,
}

pub(crate) fn append(
    change: &CheckedChangeSetAll<'_>,
    replay: Replay<'_>,
    files: SourceFiles<'_>,
    registry: &mut Registry<'_>,
) -> Result<BoundHelpers, String> {
    change.apply_site(files)?;
    if replay.witness != replay.trusted || registry.profile != c::PointerWidth::Bits64 {
        return Err(HELPERS.into());
    }
    let (mut program, caps, targets) = aeneas_core::lower_change_helpers(replay.witness, files)?;
    let layouts = [EVENT, ELEMENT].map(|name| {
        let id = *registry.record_ids.get(name).ok_or(HELPERS)?;
        if registry
            .record_ids
            .values()
            .filter(|&&value| value == id)
            .count()
            != 1
        {
            return Err(HELPERS);
        }
        Ok(id)
    });
    let [event, element] = layouts;
    let records = [event?, element?];
    if !records.iter().enumerate().all(|(local, destination)| {
        program.records.get(local) == registry.program.records.get(destination.0)
            && program.records.get(local).is_some()
    }) || program.functions.len() != 7
        || caps.len() != 3
        || targets.imports.len() != 3
        || !targets.owned_imports.is_empty()
        || !targets.wire_imports.is_empty()
        || !targets.wire_fields.is_empty()
        || targets.external.is_some()
    {
        return Err(HELPERS.into());
    }
    let empty = c::ExternalAbi {
        roots: vec![],
        capabilities: vec![],
    };
    let abi = registry.targets.external.as_ref().unwrap_or(&empty);
    let size = registry.capabilities.len();
    if registry
        .targets
        .imports
        .iter()
        .chain(&registry.targets.owned_imports)
        .chain(&registry.targets.wire_imports)
        .any(|host| host.capability.0 >= size)
        || registry
            .targets
            .wire_fields
            .iter()
            .any(|field| field.capability.0 >= size)
        || abi.capabilities.iter().any(|effect| effect.id.0 >= size)
    {
        return Err(HELPERS.into());
    }
    let mut additions = vec![];
    let mut remapped = Vec::with_capacity(caps.len());
    let mut checked = None;
    for (local, capability) in caps.into_iter().enumerate() {
        let origin = targets
            .imports
            .iter()
            .find(|item| item.capability.0 == local)
            .ok_or(HELPERS)?;
        match capability.name.as_str() {
            "dom_closest" if change.closest.matches(origin, &capability) => {}
            "dom_checked" if change.checked.matches(origin, &capability) => {}
            "dom_get_id" => {}
            _ => return Err(HELPERS.into()),
        }
        let name_matches = registry
            .capabilities
            .iter()
            .filter(|cap| cap.name == capability.name)
            .count();
        let target_exists = registry
            .targets
            .imports
            .iter()
            .chain(&registry.targets.owned_imports)
            .chain(&registry.targets.wire_imports)
            .any(|host| {
                host.specifier == origin.specifier && host.exported_name == origin.exported_name
            });
        let id = if name_matches != 0 || target_exists {
            if name_matches != 1 {
                return Err(HELPERS.into());
            }
            resolve_ordinary_host(
                &registry.targets,
                &registry.capabilities,
                abi,
                (&origin.specifier, &origin.exported_name),
                &capability,
            )?
            .capability
        } else {
            let id = c::HostCapabilityId(size + additions.len());
            additions.push((
                capability.clone(),
                HostMapping {
                    capability: id,
                    specifier: origin.specifier.clone(),
                    exported_name: origin.exported_name.clone(),
                },
            ));
            id
        };
        if capability.name == "dom_checked" {
            checked = Some(id);
        }
        remapped.push(id);
    }
    let checked = checked.ok_or(HELPERS)?;
    let first = registry.program.functions.len();
    relocate(&mut program.functions, records, first, &remapped)?;
    for (cap, target) in additions {
        registry.capabilities.push(cap);
        registry.targets.imports.push(target);
    }
    registry.program.functions.extend(program.functions);
    Ok(BoundHelpers {
        matches: c::FunctionId(first),
        target: c::FunctionId(first + 1),
        event: c::FunctionId(first + 3),
        closest: c::FunctionId(first + 4),
        checked,
    })
}

fn relocate(
    bodies: &mut [c::Function],
    records: [c::RecordId; 2],
    first: usize,
    hosts: &[c::HostCapabilityId],
) -> Result<(), String> {
    let record = |old: c::RecordId| records.get(old.0).copied().ok_or(HELPERS);
    let ty = |value| match value {
        c::Type::Record(id) => Ok(c::Type::Record(record(id)?)),
        c::Type::OptionalRecord(id) => Ok(c::Type::OptionalRecord(record(id)?)),
        c::Type::UInt(c::UInt::U32) | c::Type::Str | c::Type::OptionalU32 | c::Type::Bool => {
            Ok(value)
        }
        _ => Err(HELPERS),
    };
    let count = bodies.len();
    for body in bodies {
        for parameter in &mut body.parameters {
            *parameter = ty(*parameter)?;
        }
        body.result = ty(body.result)?;
        for block in &mut body.blocks {
            for (_, parameter) in &mut block.parameters {
                *parameter = ty(*parameter)?;
            }
            for instruction in &mut block.instructions {
                match &mut instruction.operation {
                    c::Operation::Record { record: id, .. }
                    | c::Operation::OptionalRecordNone(id) => *id = record(*id)?,
                    c::Operation::Call { function, .. } if function.0 < count => {
                        function.0 += first
                    }
                    c::Operation::HostCall { capability, .. } => {
                        *capability = *hosts.get(capability.0).ok_or(HELPERS)?
                    }
                    c::Operation::Literal(_)
                    | c::Operation::Compare { .. }
                    | c::Operation::RecordField { .. }
                    | c::Operation::OptionalRecordSome(_)
                    | c::Operation::OptionalU32None
                    | c::Operation::OptionalU32Some(_) => {}
                    _ => return Err(HELPERS.into()),
                }
            }
        }
    }
    Ok(())
}
