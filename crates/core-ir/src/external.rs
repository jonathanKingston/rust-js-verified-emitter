//! Opt-in external identities and the closed host effects which can observe them.
//! Values carry host tokens. They do not grant access to the private Core heap.
use crate::{
    Export, Function, FunctionId, HostCapability, HostCapabilityId, Operation, RecordAccess,
    RecordId, RecordLayout, Type, UInt, VectorElement,
};
use std::{collections::BTreeSet, fmt};

/// The selected nominal layout and access for an external identity.
/// This tag determines the available effects. The host supplies observations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExternalType {
    Record {
        record: RecordId,
        access: RecordAccess,
    },
    Vector {
        element: RecordId,
        access: RecordAccess,
    },
    /// An ordinary late property value. The layout identifies a declared
    /// u32 field, while the host owns the unconverted observed value.
    U32Observation { record: RecordId, field: usize },
    /// The original null or wrapper observation, with no new guard.
    OptionalU32Observation { record: RecordId, field: usize },
    /// An unconverted late observation of a declared Bool or String field.
    DataObservation { record: RecordId, field: usize },
    /// A fresh array of detached, ordered data rows for a checked consumer.
    DetachedVector { element: RecordId },
}

impl ExternalType {
    pub(crate) fn layout(self) -> RecordId {
        match self {
            Self::Record { record, .. }
            | Self::U32Observation { record, .. }
            | Self::OptionalU32Observation { record, .. }
            | Self::DataObservation { record, .. } => record,
            Self::Vector { element, .. } | Self::DetachedVector { element } => element,
        }
    }
}

/// Identity supplied by the reference host or its approved root caller.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternalHandle {
    kind: ExternalType,
    token: u64,
}

impl ExternalHandle {
    pub fn new(kind: ExternalType, token: u64) -> Self {
        Self { kind, token }
    }

    pub fn kind(&self) -> ExternalType {
        self.kind
    }

    pub fn token(&self) -> u64 {
        self.token
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExternalEffect {
    /// Capture the current property value from the writable external root.
    CaptureVector {
        record: RecordId,
        field: usize,
        access: RecordAccess,
    },
    /// Capture the current identity in one nominal record field. Access may
    /// stay the same or become readonly.
    CaptureRecord {
        record: RecordId,
        field: usize,
        parent_access: RecordAccess,
        access: RecordAccess,
    },
    /// Reborrow the same live record with readonly access, with no lookup.
    ShareRecord {
        record: RecordId,
    },
    ReadU32Field {
        record: RecordId,
        field: usize,
        access: RecordAccess,
    },
    ReadDataField {
        record: RecordId,
        field: usize,
        access: RecordAccess,
    },
    ReadOptionalU32Field {
        record: RecordId,
        field: usize,
        access: RecordAccess,
    },
    IsNullOptionalU32 {
        record: RecordId,
        field: usize,
    },
    ReadOptionalU32Payload {
        record: RecordId,
        field: usize,
    },
    EqualsU32 {
        record: RecordId,
        field: usize,
    },
    CheckedAddU32 {
        record: RecordId,
        field: usize,
    },
    WriteU32Field {
        record: RecordId,
        field: usize,
    },
    /// Write an independently typed value to the declared external field.
    WriteDataField {
        record: RecordId,
        field: usize,
    },
    /// Construct one nominal element from its declared fields and invoke
    /// the captured vector's native append method. An observed u32 field may
    /// supply another declared u32 field without normalizing its value.
    AppendRecord {
        element: RecordId,
    },
    /// Allocate a fresh staging array of one nominal record type.
    EmptyDetachedVector {
        element: RecordId,
    },
    /// Construct an ordered data record and pass it to an authorized checked
    /// owned-record consumer, preserving any staged observations.
    CallDetachedRecord {
        record: RecordId,
        checked_host: HostCapabilityId,
    },
    /// Compare zero with an ordinary observation of a readonly capture's length.
    LengthPositive {
        element: RecordId,
    },
    /// Compare a readonly capture's observed length with its full-width index.
    IndexBelowLength {
        element: RecordId,
    },
    /// Compare a witnessed u32 cursor in its original Number representation.
    IndexU32BelowLength {
        element: RecordId,
    },
    /// Observe this capture's current length, check the original usize, then
    /// read one element identity with the same access as the captured vector.
    IndexRecord {
        element: RecordId,
        access: RecordAccess,
    },
    /// Look up a witnessed u32 cursor without changing its Number representation.
    IndexU32Record {
        element: RecordId,
        access: RecordAccess,
    },
    /// Check zero against a writable capture's fresh length, then remove in place.
    RemoveFirst {
        element: RecordId,
    },
    /// Observe the removed record's field inside an approved checked host call.
    /// The observed value never becomes a typed Core scalar on its own.
    CallU32Field {
        record: RecordId,
        field: usize,
        checked_host: HostCapabilityId,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExternalCapability {
    pub id: HostCapabilityId,
    pub effect: ExternalEffect,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternalAbi {
    pub roots: Vec<FunctionId>,
    pub capabilities: Vec<ExternalCapability>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExternalAbiError {
    NoRoots,
    InvalidRoot(FunctionId),
    InvalidCapability(HostCapabilityId),
}

impl fmt::Display for ExternalAbiError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for ExternalAbiError {}

impl ExternalAbi {
    pub fn effect(&self, id: HostCapabilityId) -> Option<ExternalEffect> {
        self.capabilities
            .iter()
            .find(|entry| entry.id == id)
            .map(|entry| entry.effect)
    }

    /// A checked external root can pass a live capability to a private
    /// function expecting that capability. Public entry wrappers still guard
    /// their arguments, so an internal call cannot bypass a public wrapper.
    pub(crate) fn private_functions(
        &self,
        functions: &[Function],
        exports: &[Export],
    ) -> BTreeSet<usize> {
        let public: BTreeSet<_> = exports.iter().map(|export| export.function.0).collect();
        let mut private = BTreeSet::new();
        let mut pending: Vec<_> = self.roots.iter().map(|root| root.0).collect();
        while let Some(index) = pending.pop() {
            for operation in functions[index].blocks.iter().flat_map(|block| {
                block
                    .instructions
                    .iter()
                    .map(|instruction| &instruction.operation)
            }) {
                let Operation::Call { function, .. } = operation else {
                    continue;
                };
                if !public.contains(&function.0)
                    && functions.get(function.0).is_some_and(|callee| {
                        callee
                            .parameters
                            .iter()
                            .any(|ty| matches!(ty, Type::External(_)))
                    })
                    && private.insert(function.0)
                {
                    pending.push(function.0);
                }
            }
        }
        private
    }

    pub(crate) fn validate(
        &self,
        functions: &[Function],
        exports: &[Export],
        records: &[RecordLayout],
        hosts: &[HostCapability],
    ) -> Result<(), ExternalAbiError> {
        if self.roots.is_empty() {
            return Err(ExternalAbiError::NoRoots);
        }
        let mut roots = BTreeSet::new();
        for &id in &self.roots {
            let function = functions
                .get(id.0)
                .ok_or(ExternalAbiError::InvalidRoot(id))?;
            let [
                Type::External(ExternalType::Record {
                    record,
                    access: RecordAccess::ReadWrite,
                }),
                scalars @ ..,
            ] = function.parameters.as_slice()
            else {
                return Err(ExternalAbiError::InvalidRoot(id));
            };
            if !roots.insert(id.0)
                || function.result != Type::Unit
                || scalars.iter().any(|ty| *ty != Type::UInt(UInt::U32))
                || records.get(record.0).is_none()
                || !exports.iter().any(|export| export.function == id)
            {
                return Err(ExternalAbiError::InvalidRoot(id));
            }
        }

        let mut effects = BTreeSet::new();
        for entry in &self.capabilities {
            let wrong = ExternalAbiError::InvalidCapability(entry.id);
            let host = hosts.get(entry.id.0).ok_or_else(|| wrong.clone())?;
            if !effects.insert(entry.id.0) {
                return Err(wrong);
            }
            let field_type = |id: RecordId, field: usize| {
                records
                    .get(id.0)
                    .and_then(|record| record.fields.get(field))
                    .map(|field| field.ty)
            };
            let record = |record, access| Type::External(ExternalType::Record { record, access });
            let vector = |element, access| Type::External(ExternalType::Vector { element, access });
            let readonly = RecordAccess::ReadOnly;
            let writable = RecordAccess::ReadWrite;
            let observed_u32 = |record, field| {
                if !matches!(
                    field_type(record, field),
                    Some(Type::UInt(UInt::U32) | Type::OptionalU32)
                ) {
                    return Err(wrong.clone());
                }
                Ok(Type::External(ExternalType::U32Observation {
                    record,
                    field,
                }))
            };
            let observed_optional = |record, field| {
                if field_type(record, field) != Some(Type::OptionalU32) {
                    return Err(wrong.clone());
                }
                Ok(Type::External(ExternalType::OptionalU32Observation {
                    record,
                    field,
                }))
            };
            let detached_vector =
                |element| Type::External(ExternalType::DetachedVector { element });
            let data_matches = |actual, expected, detached| match (actual, expected) {
                (
                    Type::External(ExternalType::U32Observation { record, field }),
                    Type::UInt(UInt::U32),
                ) => observed_u32(record, field).is_ok(),
                (
                    Type::External(ExternalType::DataObservation { record, field }),
                    ty @ (Type::Bool | Type::String),
                ) => detached && field_type(record, field) == Some(ty),
                (actual, expected @ (Type::Bool | Type::UInt(UInt::U32) | Type::String)) => {
                    actual == expected
                }
                (actual, Type::Vector(VectorElement::Record(element))) => {
                    detached && actual == detached_vector(element)
                }
                _ => false,
            };
            let (parameters, result) = match entry.effect {
                ExternalEffect::CaptureVector {
                    record: root,
                    field,
                    access,
                } => {
                    let Some(Type::Vector(VectorElement::Record(element))) =
                        field_type(root, field)
                    else {
                        return Err(wrong);
                    };
                    let parent_access = match host.parameters.as_slice() {
                        [
                            Type::External(ExternalType::Record {
                                record,
                                access: RecordAccess::ReadOnly,
                            }),
                        ] if *record == root && access == readonly => readonly,
                        _ => writable,
                    };
                    (vec![record(root, parent_access)], vector(element, access))
                }
                ExternalEffect::CaptureRecord {
                    record: parent,
                    field,
                    parent_access,
                    access,
                } => {
                    let Some(Type::Record(child)) = field_type(parent, field) else {
                        return Err(wrong);
                    };
                    if parent_access == readonly && access == writable {
                        return Err(wrong);
                    }
                    (vec![record(parent, parent_access)], record(child, access))
                }
                ExternalEffect::ShareRecord { record: id } => {
                    (vec![record(id, writable)], record(id, readonly))
                }
                ExternalEffect::ReadU32Field {
                    record: parent,
                    field,
                    access,
                } => {
                    if field_type(parent, field) != Some(Type::UInt(UInt::U32)) {
                        return Err(wrong);
                    }
                    (vec![record(parent, access)], observed_u32(parent, field)?)
                }
                ExternalEffect::ReadDataField {
                    record: parent,
                    field,
                    access,
                } => {
                    if !matches!(field_type(parent, field), Some(Type::Bool | Type::String)) {
                        return Err(wrong);
                    }
                    (
                        vec![record(parent, access)],
                        Type::External(ExternalType::DataObservation {
                            record: parent,
                            field,
                        }),
                    )
                }
                ExternalEffect::ReadOptionalU32Field {
                    record: parent,
                    field,
                    access,
                } => (
                    vec![record(parent, access)],
                    observed_optional(parent, field)?,
                ),
                ExternalEffect::IsNullOptionalU32 {
                    record: parent,
                    field,
                } => (vec![observed_optional(parent, field)?], Type::Bool),
                ExternalEffect::ReadOptionalU32Payload {
                    record: parent,
                    field,
                } => (
                    vec![observed_optional(parent, field)?],
                    observed_u32(parent, field)?,
                ),
                ExternalEffect::EqualsU32 {
                    record: parent,
                    field,
                } => (
                    vec![observed_u32(parent, field)?, Type::UInt(UInt::U32)],
                    Type::Bool,
                ),
                ExternalEffect::CheckedAddU32 {
                    record: parent,
                    field,
                } => {
                    let raw = observed_u32(parent, field)?;
                    (vec![raw, Type::UInt(UInt::U32)], raw)
                }
                ExternalEffect::WriteU32Field {
                    record: parent,
                    field,
                } => {
                    if field_type(parent, field) != Some(Type::UInt(UInt::U32)) {
                        return Err(wrong);
                    }
                    (
                        vec![record(parent, writable), observed_u32(parent, field)?],
                        Type::Unit,
                    )
                }
                ExternalEffect::WriteDataField {
                    record: parent,
                    field,
                } => {
                    let Some(
                        value @ (Type::UInt(UInt::U32)
                        | Type::Bool
                        | Type::String
                        | Type::Enum(_)
                        | Type::OptionalU32),
                    ) = field_type(parent, field)
                    else {
                        return Err(wrong);
                    };
                    (vec![record(parent, writable), value], Type::Unit)
                }
                ExternalEffect::AppendRecord { element } => {
                    let layout = records.get(element.0).ok_or_else(|| wrong.clone())?;
                    let Some((receiver, fields)) = host.parameters.split_first() else {
                        return Err(wrong);
                    };
                    let detached = *receiver == detached_vector(element);
                    if (!detached && *receiver != vector(element, writable))
                        || fields.len() != layout.fields.len()
                        || !fields.iter().zip(&layout.fields).all(|(&actual, field)| {
                            !matches!(field.ty, Type::Vector(_))
                                && data_matches(actual, field.ty, detached)
                        })
                    {
                        return Err(wrong);
                    }
                    (host.parameters.clone(), Type::Unit)
                }
                ExternalEffect::EmptyDetachedVector { element } => {
                    let layout = records.get(element.0).ok_or_else(|| wrong.clone())?;
                    if !layout.fields.iter().all(|field| {
                        matches!(field.ty, Type::Bool | Type::UInt(UInt::U32) | Type::String)
                    }) {
                        return Err(wrong);
                    }
                    (vec![], detached_vector(element))
                }
                ExternalEffect::CallDetachedRecord {
                    record,
                    checked_host,
                } => {
                    let layout = records.get(record.0).ok_or_else(|| wrong.clone())?;
                    let Some((Type::Str, fields)) = host.parameters.split_first() else {
                        return Err(wrong);
                    };
                    if fields.len() != layout.fields.len()
                        || !fields
                            .iter()
                            .zip(&layout.fields)
                            .all(|(&actual, field)| data_matches(actual, field.ty, true))
                        || hosts.get(checked_host.0).is_none_or(|checked| {
                            checked.parameters != [Type::Str, Type::Record(record)]
                                || checked.result != Type::Unit
                        })
                    {
                        return Err(wrong);
                    }
                    (host.parameters.clone(), Type::Unit)
                }
                ExternalEffect::LengthPositive { element } => {
                    (vec![vector(element, readonly)], Type::Bool)
                }
                ExternalEffect::IndexBelowLength { element } => (
                    vec![vector(element, readonly), Type::UInt(UInt::Usize)],
                    Type::Bool,
                ),
                ExternalEffect::IndexU32BelowLength { element } => (
                    vec![vector(element, readonly), Type::UInt(UInt::U32)],
                    Type::Bool,
                ),
                ExternalEffect::IndexRecord { element, access } => (
                    vec![vector(element, access), Type::UInt(UInt::Usize)],
                    record(element, access),
                ),
                ExternalEffect::IndexU32Record { element, access } => (
                    vec![vector(element, access), Type::UInt(UInt::U32)],
                    record(element, access),
                ),
                ExternalEffect::RemoveFirst { element } => {
                    (vec![vector(element, writable)], record(element, readonly))
                }
                ExternalEffect::CallU32Field {
                    record: row,
                    field,
                    checked_host,
                } => {
                    if field_type(row, field) != Some(Type::UInt(UInt::U32))
                        || hosts.get(checked_host.0).is_none_or(|checked| {
                            checked.parameters != [Type::UInt(UInt::U32)]
                                || checked.result != Type::Unit
                        })
                    {
                        return Err(wrong);
                    }
                    (vec![record(row, readonly)], Type::Unit)
                }
            };
            if host.parameters != parameters || host.result != result {
                return Err(wrong);
            }
        }
        Ok(())
    }
}
