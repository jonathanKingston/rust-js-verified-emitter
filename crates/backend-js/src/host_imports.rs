//! Target mapping for Core calls to already checked ESM exports.
use crate::LoweringError;
use core_ir::{
    CompilationUnit, HostCapability, HostCapabilityId, Operation, OptionPayload, Type, UInt,
    VectorElement,
};
use js_tooling::{ModuleBuilder, SchemaField, Symbol};
use std::collections::{BTreeMap, BTreeSet};

/// Bind a validated semantic capability to an authorized checked export.
/// The caller supplies the target authority and its boundary contract.
pub struct HostImport<'a> {
    pub capability: HostCapabilityId,
    pub specifier: &'a str,
    pub exported_name: &'a str,
}

/// Authorize an already checked export to consume detached owned record
/// values. The caller authenticates the target and its public value schema.
pub struct CheckedOwnedRecordImport<'a> {
    pub capability: HostCapabilityId,
    pub specifier: &'a str,
    pub exported_name: &'a str,
}

/// Explicit caller authorization for an already checked optional wire producer.
/// Its fixed target ABI is exact null, or a wrapper whose `value` is the payload.
/// The caller authenticates the module and its boundary contract; this is not a
/// signature inferred from arbitrary JavaScript or a runtime structural check.
pub struct CheckedWireImport<'a> {
    pub capability: HostCapabilityId,
    pub specifier: &'a str,
    pub exported_name: &'a str,
}

/// One ordered ordinary property observation, selected from the nominal layout.
/// The target caller asserts the producer/field relationship. Labels cannot be
/// supplied independently from the checked Core layout.
pub struct WireFieldTarget {
    pub capability: HostCapabilityId,
    pub field: usize,
}

/// Explicit lazy-wire authority for a unit that also uses owned host inputs.
pub struct CheckedWireTargets<'a> {
    pub imports: &'a [CheckedWireImport<'a>],
    pub fields: &'a [WireFieldTarget],
}

pub(crate) enum Target {
    Import(Symbol),
    OwnedRecordImport(Symbol),
    Field(SchemaField),
}

pub(crate) struct Targets {
    pub entries: BTreeMap<usize, Target>,
    pub wire: bool,
}

/// The checked export enforces its own contract. A `?T` contract has the
/// default emitter's exact `null | { value }` layout, which Core shares.
fn primitive(ty: Type) -> bool {
    matches!(
        ty,
        Type::Unit
            | Type::Bool
            | Type::UInt(UInt::U32)
            | Type::Str
            | Type::String
            | Type::Option(
                OptionPayload::Bool | OptionPayload::UInt(UInt::U32) | OptionPayload::String
            )
    )
}

fn checked_owned_signature(unit: &CompilationUnit, capability: &HostCapability) -> bool {
    let mut pending = vec![];
    for &ty in &capability.parameters {
        match ty {
            Type::Record(record) => pending.push(Type::Record(record)),
            ty if primitive(ty) => {}
            _ => return false,
        }
    }
    if pending.is_empty() || !primitive(capability.result) {
        return false;
    }
    let mut seen = BTreeSet::new();
    while let Some(ty) = pending.pop() {
        match ty {
            Type::Record(record) => {
                if seen.insert(record) {
                    let Some(layout) = unit.records().get(record.0) else {
                        return false;
                    };
                    pending.extend(layout.fields.iter().map(|field| field.ty));
                }
            }
            Type::Vector(element) => pending.push(element.ty()),
            Type::Bool | Type::UInt(UInt::U32) | Type::String => {}
            _ => return false,
        }
    }
    true
}

pub(crate) fn bind(
    module: &mut ModuleBuilder,
    unit: &CompilationUnit,
    imports: &[HostImport<'_>],
    owned_imports: &[CheckedOwnedRecordImport<'_>],
    wire: Option<CheckedWireTargets<'_>>,
) -> Result<Targets, LoweringError> {
    let declared = unit.host_capabilities();
    let mut mappings = BTreeMap::new();
    for import in imports {
        let id = import.capability;
        if id.0 >= declared.len() || mappings.insert(id.0, import).is_some() {
            return Err(LoweringError::InvalidHostImport(id));
        }
    }
    let used: BTreeSet<_> = unit
        .functions()
        .iter()
        .flat_map(|function| &function.ir().blocks)
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| match instruction.operation {
            Operation::HostCall { capability, .. } => Some(capability.0),
            _ => None,
        })
        .collect();
    let mut symbols = BTreeMap::new();
    for &index in &used {
        let Some(import) = mappings.get(&index) else {
            continue;
        };
        let capability = &declared[index];
        if !primitive(capability.result) || capability.parameters.iter().any(|&ty| !primitive(ty)) {
            return Err(LoweringError::UnsupportedHostSignature(import.capability));
        }
        let symbol = module.import_named(import.specifier, import.exported_name, "host")?;
        symbols.insert(index, Target::Import(symbol));
    }
    let mut assigned: BTreeSet<_> = mappings.keys().copied().collect();
    for import in owned_imports {
        let id = import.capability;
        let Some(capability) = declared.get(id.0) else {
            return Err(LoweringError::InvalidHostImport(id));
        };
        if !assigned.insert(id.0) {
            return Err(LoweringError::InvalidHostImport(id));
        }
        if !checked_owned_signature(unit, capability) {
            return Err(LoweringError::UnsupportedHostSignature(id));
        }
        if used.contains(&id.0) {
            let symbol = module.import_named(import.specifier, import.exported_name, "host")?;
            symbols.insert(id.0, Target::OwnedRecordImport(symbol));
        }
    }
    let wire_enabled = wire.is_some();
    let CheckedWireTargets {
        imports: wire_imports,
        fields,
    } = wire.unwrap_or(CheckedWireTargets {
        imports: &[],
        fields: &[],
    });
    for import in wire_imports {
        let id = import.capability;
        let Some(capability) = declared.get(id.0) else {
            return Err(LoweringError::InvalidHostImport(id));
        };
        if !assigned.insert(id.0) {
            return Err(LoweringError::InvalidHostImport(id));
        }
        if !matches!(capability.result, Type::OptionalWireRecord(record) if record.0 < unit.records().len())
            || capability.parameters.iter().any(|&ty| !primitive(ty))
        {
            return Err(LoweringError::UnsupportedHostSignature(id));
        }
        if used.contains(&id.0) {
            let symbol = module.import_named(import.specifier, import.exported_name, "host")?;
            symbols.insert(id.0, Target::Import(symbol));
        }
    }
    for target in fields {
        let id = target.capability;
        let Some(capability) = declared.get(id.0) else {
            return Err(LoweringError::InvalidHostImport(id));
        };
        if !assigned.insert(id.0) {
            return Err(LoweringError::InvalidHostImport(id));
        }
        let [Type::WireRecord(record)] = capability.parameters.as_slice() else {
            return Err(LoweringError::UnsupportedHostSignature(id));
        };
        let Some(field) = unit
            .records()
            .get(record.0)
            .and_then(|r| r.fields.get(target.field))
        else {
            return Err(LoweringError::InvalidWireField(id));
        };
        let observation_type = match field.ty {
            Type::Vector(VectorElement::Record(element)) => Type::WireVector(element),
            ty if primitive(ty) => ty,
            _ => return Err(LoweringError::UnsupportedHostSignature(id)),
        };
        if observation_type != capability.result {
            return Err(LoweringError::UnsupportedHostSignature(id));
        }
        if used.contains(&id.0) {
            symbols.insert(id.0, Target::Field(module.admit_schema_field(&field.name)));
        }
    }
    Ok(Targets {
        entries: symbols,
        wire: wire_enabled,
    })
}
