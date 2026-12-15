//! Target authorization and guard construction for live external roots.
use crate::LoweringError;
use core_ir::{
    CompilationUnit, ExternalAbi, ExternalType, FunctionId, HostCapabilityId, RecordId, Type, UInt,
    VectorElement,
};
use js_tooling::{ModuleBuilder, RecordSchema, SchemaType, Stmt};
use std::collections::{BTreeMap, BTreeSet};

/// Explicit authority to expose selected external writable roots and implement
/// their ordered Core effects with JavaScript property and method operations.
/// Layout labels and effect roles come from the validated unit.
pub struct CheckedExternalTargets<'a> {
    pub roots: &'a [FunctionId],
    pub effects: &'a [HostCapabilityId],
}

pub(crate) fn authorize<'unit>(
    unit: &'unit CompilationUnit,
    targets: Option<CheckedExternalTargets<'_>>,
) -> Result<Option<&'unit ExternalAbi>, LoweringError> {
    let (abi, targets) = match (unit.external_abi(), targets) {
        (None, None) => return Ok(None),
        (Some(_), None) => return Err(LoweringError::UnsupportedSignature),
        (Some(abi), Some(targets)) => (abi, targets),
        (None, Some(_)) => return Err(LoweringError::InvalidExternalTargets),
    };
    let roots = targets.roots.iter().map(|id| id.0).collect::<BTreeSet<_>>();
    let effects = targets
        .effects
        .iter()
        .map(|id| id.0)
        .collect::<BTreeSet<_>>();
    if roots.len() != targets.roots.len()
        || effects.len() != targets.effects.len()
        || roots != abi.roots.iter().map(|id| id.0).collect()
        || effects != abi.capabilities.iter().map(|entry| entry.id.0).collect()
    {
        return Err(LoweringError::InvalidExternalTargets);
    }
    Ok(Some(abi))
}

pub(crate) fn schemas(
    module: &mut ModuleBuilder,
    unit: &CompilationUnit,
    abi: Option<&ExternalAbi>,
    helpers: &mut Vec<Stmt>,
    lengths: &js_tooling::ArrayLength,
) -> Result<BTreeMap<usize, RecordSchema>, LoweringError> {
    let Some(abi) = abi else {
        return Ok(BTreeMap::new());
    };
    let mut builder = GuardBuilder {
        module,
        unit,
        helpers,
        lengths,
        text: None,
        bounds: None,
        live: false,
        vectors: BTreeMap::new(),
    };
    // The host supplies the state afresh on each dispatch. A registration
    // target is private in Core, but it is a JS entry just like a public
    // external root. Share the guard builder, never the result of a check.
    let handlers = abi
        .capabilities
        .iter()
        .filter_map(|site| match site.effect {
            core_ir::ExternalEffect::RegisterEvent { target, .. } => Some(target),
            _ => None,
        });
    let mut seen = BTreeSet::new();
    abi.roots
        .iter()
        .copied()
        // Text-only decoders have a direct borrowed-text guard.
        .filter(|id| {
            !matches!(
                unit.signature(*id),
                Some(([Type::Str], Type::Option(core_ir::OptionPayload::Record(_))))
            )
        })
        .chain(handlers)
        .filter(|id| seen.insert(id.0))
        .map(|id| {
            let Some((
                [
                    Type::External(ExternalType::Record { record, access }),
                    rest @ ..,
                ],
                result @ (Type::Unit
                | Type::UInt(UInt::U32)
                | Type::Bool
                | Type::I32
                | Type::F64
                | Type::Record(_)
                | Type::String),
            )) = unit.signature(id)
            else {
                return Err(LoweringError::InvalidExternalTargets);
            };
            // Preserve the text and shared guard rules. Standalone bulk
            // updates need the same per-observation integer checks.
            builder.live = *access == core_ir::RecordAccess::ReadOnly
                || rest.last() == Some(&Type::Str)
                || matches!(result, Type::Record(_) | Type::String)
                || (result == Type::Bool && lengths.is_checked());
            Ok((id.0, builder.record(*record)?))
        })
        .collect()
}

/// A standalone counter is used for a limit test, publishing a new field
/// and checked arithmetic. A prior check cannot certify its next read.
/// Raw row identifiers used only for comparison remain opaque.
pub(crate) fn standalone_counters(
    unit: &CompilationUnit,
    abi: &ExternalAbi,
    used: &BTreeSet<usize>,
) -> BTreeSet<(RecordId, usize)> {
    use core_ir::{ExternalEffect, RecordAccess};
    let receivers: BTreeSet<_> = abi
        .roots
        .iter()
        .filter_map(|&root| match unit.signature(root) {
            Some((
                [
                    Type::External(ExternalType::Record {
                        record,
                        access: RecordAccess::ReadWrite,
                    }),
                    ..,
                ],
                Type::Bool,
            )) => Some(*record),
            _ => None,
        })
        .collect();
    abi.capabilities
        .iter()
        .filter(|entry| used.contains(&entry.id.0))
        .filter_map(|entry| match entry.effect {
            ExternalEffect::CheckedAddU32 { record, field } if receivers.contains(&record) => {
                Some((record, field))
            }
            _ => None,
        })
        .collect()
}

struct GuardBuilder<'a> {
    module: &'a mut ModuleBuilder,
    unit: &'a CompilationUnit,
    helpers: &'a mut Vec<Stmt>,
    lengths: &'a js_tooling::ArrayLength,
    text: Option<SchemaType>,
    live: bool,
    bounds: Option<SchemaType>,
    vectors: BTreeMap<(RecordId, bool), SchemaType>,
}

impl GuardBuilder<'_> {
    fn record(&mut self, record: RecordId) -> Result<RecordSchema, LoweringError> {
        let fields = &self.unit.records()[record.0].fields;
        Ok(RecordSchema::new(
            fields
                .iter()
                .map(|field| {
                    Ok((
                        self.module.admit_schema_field(&field.name),
                        self.field(field.ty)?,
                    ))
                })
                .collect::<Result<_, LoweringError>>()?,
        )?)
    }

    fn field(&mut self, ty: Type) -> Result<SchemaType, LoweringError> {
        Ok(match ty {
            Type::Bool => SchemaType::Bool,
            Type::I32 => SchemaType::I32,
            Type::F64 => SchemaType::F64,
            Type::UInt(UInt::U32) if self.live => {
                if let Some(guard) = &self.bounds {
                    return Ok(guard.clone());
                }
                let (bound, helper) = SchemaType::live_u32(self.module)?;
                self.helpers.push(helper);
                self.bounds = Some(bound.clone());
                bound
            }
            Type::UInt(UInt::U32) => SchemaType::U32,
            Type::Option(core_ir::OptionPayload::UInt(core_ir::UInt::U32)) => {
                SchemaType::optional(self.module, SchemaType::U32)
            }
            Type::Enum(layout) => {
                SchemaType::enumeration(self.unit.enums()[layout.0].discriminants.clone())?
            }
            Type::Record(record) => SchemaType::Record(self.record(record)?),
            Type::String => {
                if let Some(text) = &self.text {
                    return Ok(text.clone());
                }
                let (text, helper) = SchemaType::text(self.module)?;
                self.helpers.push(helper);
                self.text = Some(text.clone());
                text
            }
            Type::Vector(VectorElement::Record(record)) => {
                if let Some(vector) = self.vectors.get(&(record, self.live)) {
                    return Ok(vector.clone());
                }
                let item = SchemaType::Record(self.record(record)?);
                let (vector, helper) =
                    SchemaType::vector_with_length(self.module, &item, self.lengths)?;
                self.helpers.push(helper);
                self.vectors.insert((record, self.live), vector.clone());
                vector
            }
            _ => return Err(LoweringError::UnsupportedSignature),
        })
    }
}
