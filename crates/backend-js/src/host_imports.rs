//! Target mapping for Core calls to already checked ESM exports.
use crate::LoweringError;
use core_ir::{CompilationUnit, HostCapabilityId, Operation, Type, UInt};
use js_tooling::{ModuleBuilder, Symbol};
use std::collections::{BTreeMap, BTreeSet};

/// Bind a validated semantic capability to an authorized checked export.
/// The caller supplies the target authority and its boundary contract.
pub struct HostImport<'a> {
    pub capability: HostCapabilityId,
    pub specifier: &'a str,
    pub exported_name: &'a str,
}

fn primitive(ty: Type) -> bool {
    matches!(
        ty,
        Type::Unit | Type::Bool | Type::UInt(UInt::U32) | Type::Str | Type::String
    )
}

pub(crate) fn bind(
    module: &mut ModuleBuilder,
    unit: &CompilationUnit,
    imports: &[HostImport<'_>],
) -> Result<BTreeMap<usize, Symbol>, LoweringError> {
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
    for index in used {
        let Some(import) = mappings.get(&index) else {
            continue;
        };
        let capability = &declared[index];
        if !primitive(capability.result) || capability.parameters.iter().any(|&ty| !primitive(ty)) {
            return Err(LoweringError::UnsupportedHostSignature(import.capability));
        }
        let symbol = module.import_named(import.specifier, import.exported_name, "host")?;
        symbols.insert(index, symbol);
    }
    Ok(symbols)
}
