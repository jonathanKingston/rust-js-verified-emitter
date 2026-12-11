//! Join checked functional fragments in the caller's Aeneas unit. The
//! ordinary prefix and its nominal registries still come from the caller.
use super::{HostMapping, HostTargets, Program, validate_program};
use crate::{
    aeneas_drain::{CheckedDrain, DrainArtifacts, FunctionalReplay, LayoutTables, prepare_drain},
    aeneas_mount_listeners::{CheckedMountListeners, prepare_mount_listeners},
};
use core_ir as c;
use std::collections::{BTreeMap, BTreeSet};

#[cfg(test)]
pub(crate) mod scoped_event;

pub struct CheckedFragments {
    drain: CheckedDrain,
    listeners: CheckedMountListeners,
}

/// Both witnesses are replayed by the compiler's trusted Lean driver against
/// the same original source. Candidate artifact bytes cannot supply replay.
pub fn prepare(
    drain: DrainArtifacts<'_>,
    drain_replay: FunctionalReplay<'_>,
    listeners: &[u8],
    listeners_replay: &[u8],
) -> Result<CheckedFragments, String> {
    let source = drain.source;
    let drain = prepare_drain(drain, drain_replay)?;
    let listeners = prepare_mount_listeners(listeners, listeners_replay, source)?;
    if drain.app_nominal() != listeners.app_nominal()
        || drain.declaration() == listeners.declaration()
    {
        return Err(
            "Aeneas live fragments require distinct roots over the same original App".into(),
        );
    }
    Ok(CheckedFragments { drain, listeners })
}

/// IDs refer to the existing checked Aeneas lowering before the two roots
/// and their private listener function are appended.
pub struct Registry<'a> {
    pub program: Program,
    pub profile: c::PointerWidth,
    pub declarations: BTreeMap<String, c::FunctionId>,
    pub record_ids: &'a BTreeMap<String, c::RecordId>,
    pub enum_ids: &'a BTreeMap<String, c::EnumId>,
    pub capabilities: Vec<c::HostCapability>,
    pub targets: HostTargets,
}

pub struct SelectedExport<'a> {
    pub declaration: &'a str,
    pub public_name: &'a str,
}

impl CheckedFragments {
    pub(crate) fn mount_declaration(&self) -> &str {
        self.listeners.declaration()
    }

    pub(crate) fn unmount_declaration(&self) -> &str {
        self.drain.declaration()
    }

    /// The separately certified drain may import its original ordinary host
    /// even when that host is absent from the mount's exact source document.
    pub(crate) fn enroll_drain_host(&self, registry: &mut Registry<'_>) {
        let (binding, capability) = self.drain.checked_host();
        if registry
            .capabilities
            .iter()
            .any(|existing| existing.name == capability.name)
            || registry
                .targets
                .imports
                .iter()
                .chain(&registry.targets.owned_imports)
                .chain(&registry.targets.wire_imports)
                .any(|existing| {
                    existing.specifier == binding.specifier
                        && existing.exported_name == binding.exported_name
                })
        {
            // Assembly still checks an existing import for the exact authority
            // and rejects a conflicting binding.
            return;
        }
        registry.targets.imports.push(HostMapping {
            capability: c::HostCapabilityId(registry.capabilities.len()),
            specifier: binding.specifier.clone(),
            exported_name: binding.exported_name.clone(),
        });
        registry.capabilities.push(capability.clone());
    }

    pub(crate) fn mount_app_nominal(&self) -> &str {
        self.listeners.app_nominal()
    }

    pub fn selectors(&self) -> (&str, &str) {
        self.listeners.selectors()
    }

    /// The caller lowers the already-checked mount prefix, ending its only
    /// successful path with the private listener call. The helper has no
    /// declaration or export entry and cannot be linked from any other body.
    pub fn assemble(
        &self,
        registry: Registry<'_>,
        selected: &[SelectedExport<'_>],
        mount_prefix: impl FnOnce(c::FunctionId) -> Result<c::Function, String>,
    ) -> Result<(c::CompilationUnit, HostTargets), String> {
        let Registry {
            mut program,
            profile,
            mut declarations,
            record_ids,
            enum_ids,
            mut capabilities,
            mut targets,
        } = registry;
        if profile != c::PointerWidth::Bits64 {
            return Err("Aeneas live assembly differs from its checked pointer profile".into());
        }
        check_registry(
            declarations.iter().map(|(name, id)| (name, id.0)),
            program.functions.len(),
        )?;
        check_registry(
            record_ids.iter().map(|(name, id)| (name, id.0)),
            program.records.len(),
        )?;
        check_registry(
            enum_ids.iter().map(|(name, id)| (name, id.0)),
            program.enums.len(),
        )?;
        if record_ids.len() != program.records.len() || enum_ids.len() != program.enums.len() {
            return Err("Aeneas live assembly needs all original nominal layout identities".into());
        }

        let mount_id = c::FunctionId(program.functions.len());
        let unmount_id = c::FunctionId(mount_id.0 + 1);
        let tail_id = c::FunctionId(unmount_id.0 + 1);
        for (name, id) in [
            (self.listeners.declaration(), mount_id),
            (self.drain.declaration(), unmount_id),
        ] {
            if declarations.insert(name.to_owned(), id).is_some() {
                return Err("Aeneas live root is already enrolled in the caller".into());
            }
        }
        let exports = selected
            .iter()
            .map(|export| {
                Ok(c::Export {
                    name: export.public_name.to_owned(),
                    function: *declarations
                        .get(export.declaration)
                        .ok_or("Aeneas live export is missing its exact declaration")?,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        if ![mount_id, unmount_id]
            .iter()
            .all(|id| exports.iter().any(|export| export.function == *id))
        {
            return Err("Aeneas live assembly must export both checked roots".into());
        }

        let mut abi = targets.external.take().unwrap_or(c::ExternalAbi {
            roots: vec![],
            capabilities: vec![],
        });
        if abi.roots.iter().any(|root| root.0 >= mount_id.0)
            || abi
                .capabilities
                .iter()
                .any(|effect| effect.id.0 >= capabilities.len())
        {
            return Err("Aeneas caller live registry refers to an unenrolled entry".into());
        }
        let (binding, capability) = self.listeners.checked_host();
        let listen = resolve_ordinary_host(
            &targets,
            &capabilities,
            &abi,
            (&binding.specifier, &binding.exported_name),
            capability,
        )?;
        let (binding, capability) = self.drain.checked_host();
        let remove = resolve_ordinary_host(
            &targets,
            &capabilities,
            &abi,
            (&binding.specifier, &binding.exported_name),
            capability,
        )?;
        let layouts = LayoutTables {
            record_ids,
            enum_ids,
            records: &program.records,
            enums: &program.enums,
        };
        let tail = self.listeners.lower(&layouts, listen, &capabilities)?;
        let mount = mount_prefix(tail_id)?;
        if !mount_returns_tail(&mount, tail_id, tail.result)
            || program
                .functions
                .iter()
                .any(|function| tail_calls(function, tail_id) != 0)
        {
            return Err(
                "Aeneas listener tail must be private and returned by its mount root".into(),
            );
        }
        let unmount =
            self.drain
                .lower(&layouts, remove, unmount_id, &mut capabilities, &mut abi)?;
        program.functions.extend([mount, unmount, tail]);
        let unit = validate_program(
            program,
            profile,
            c::Boundary::CheckedRustScalars,
            exports,
            capabilities,
            Some(abi.clone()),
        )?;
        targets.external = Some(abi);
        Ok((unit, targets))
    }
}

fn check_registry<'a>(
    entries: impl IntoIterator<Item = (&'a String, usize)>,
    size: usize,
) -> Result<(), String> {
    let mut ids = BTreeSet::new();
    for (name, id) in entries {
        if !name.contains('.')
            || name.split('.').any(str::is_empty)
            || id >= size
            || !ids.insert(id)
        {
            return Err(
                "Aeneas live assembly found an invalid or aliased declaration identity".into(),
            );
        }
    }
    Ok(())
}

pub(crate) fn resolve_ordinary_host<'a>(
    targets: &'a HostTargets,
    capabilities: &[c::HostCapability],
    abi: &c::ExternalAbi,
    (specifier, exported_name): (&str, &str),
    checked_capability: &c::HostCapability,
) -> Result<&'a HostMapping, String> {
    let mut matches = targets.imports.iter().filter(|host| {
        (host.specifier == specifier && host.exported_name == exported_name)
            || capabilities
                .get(host.capability.0)
                .is_some_and(|cap| cap.name == checked_capability.name)
    });
    let host = matches
        .next()
        .ok_or("Aeneas live host is missing from the checked import registry")?;
    if matches.next().is_some()
        || host.specifier != specifier
        || host.exported_name != exported_name
        || capabilities.get(host.capability.0) != Some(checked_capability)
        || targets
            .owned_imports
            .iter()
            .chain(&targets.wire_imports)
            .any(|target| target.capability == host.capability)
        || targets
            .wire_fields
            .iter()
            .any(|field| field.capability == host.capability)
        || abi.effect(host.capability).is_some()
    {
        return Err("Aeneas live host differs from its original authorized ordinary import".into());
    }
    Ok(host)
}

/// Enroll ordinary imports already authenticated by the Aeneas host linker.
/// The registry must agree with any existing import, and enrollment is atomic.
pub(crate) fn enroll_ordinary_imports(
    registry: &mut Registry<'_>,
    capabilities: Vec<c::HostCapability>,
    imports: &[HostMapping],
) -> Result<Vec<c::HostCapabilityId>, String> {
    const IMPORT: &str = "Aeneas ordinary imports differ from the checked registry";
    let empty = c::ExternalAbi {
        roots: vec![],
        capabilities: vec![],
    };
    let abi = registry.targets.external.as_ref().unwrap_or(&empty);
    let registered = registry
        .targets
        .imports
        .iter()
        .chain(&registry.targets.owned_imports)
        .chain(&registry.targets.wire_imports);
    let size = registry.capabilities.len();
    if imports.len() != capabilities.len()
        || registered.clone().any(|host| host.capability.0 >= size)
        || registry
            .targets
            .wire_fields
            .iter()
            .any(|field| field.capability.0 >= size)
        || abi.capabilities.iter().any(|effect| effect.id.0 >= size)
    {
        return Err(IMPORT.into());
    }
    let mut names = BTreeSet::new();
    let mut targets = BTreeSet::new();
    let mut additions = vec![];
    let mut remapped = Vec::with_capacity(capabilities.len());
    for (local, capability) in capabilities.into_iter().enumerate() {
        let origin = imports
            .iter()
            .find(|host| host.capability.0 == local)
            .ok_or(IMPORT)?;
        let target = (origin.specifier.as_str(), origin.exported_name.as_str());
        if !names.insert(capability.name.clone()) || !targets.insert(target) {
            return Err(IMPORT.into());
        }
        let matching_names = registry
            .capabilities
            .iter()
            .filter(|cap| cap.name == capability.name)
            .count();
        let target_exists = registered
            .clone()
            .any(|host| (host.specifier.as_str(), host.exported_name.as_str()) == target);
        let id = if matching_names != 0 || target_exists {
            if matching_names != 1 {
                return Err(IMPORT.into());
            }
            resolve_ordinary_host(
                &registry.targets,
                &registry.capabilities,
                abi,
                target,
                &capability,
            )?
            .capability
        } else {
            let id = c::HostCapabilityId(size + additions.len());
            additions.push((
                capability,
                HostMapping {
                    capability: id,
                    specifier: origin.specifier.clone(),
                    exported_name: origin.exported_name.clone(),
                },
            ));
            id
        };
        remapped.push(id);
    }
    for (capability, target) in additions {
        registry.capabilities.push(capability);
        registry.targets.imports.push(target);
    }
    Ok(remapped)
}

fn tail_calls(function: &c::Function, tail: c::FunctionId) -> usize {
    function.blocks.iter()
        .flat_map(|block| &block.instructions)
        .filter(|instruction| matches!(instruction.operation, c::Operation::Call { function, .. } if function == tail))
        .count()
}

fn mount_returns_tail(mount: &c::Function, tail: c::FunctionId, app: c::Type) -> bool {
    if !mount.parameters.is_empty() || mount.result != app || tail_calls(mount, tail) != 1 {
        return false;
    }
    let mut returns = mount.blocks.iter().filter_map(|block| {
        let c::Terminator::Return(result) = block.terminator else {
            return None;
        };
        Some((result, block.instructions.last()))
    });
    matches!(
        (returns.next(), returns.next()),
        (Some((returned, Some(c::Instruction {
            result, operation: c::Operation::Call { function, .. },
        }))), None) if returned == *result && *function == tail
    )
}
