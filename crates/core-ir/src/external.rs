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
}

impl ExternalType {
    pub(crate) fn layout(self) -> RecordId {
        match self {
            Self::Record { record, .. } => record,
            Self::Vector { element, .. } => element,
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
    /// Compare zero with an ordinary observation of a readonly capture's length.
    LengthPositive { element: RecordId },
    /// Check zero against a writable capture's fresh length, then remove in place.
    RemoveFirst { element: RecordId },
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
        let mut layouts = BTreeSet::new();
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
            layouts.insert(*record);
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
            let (parameter, result) = match entry.effect {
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
                    if !layouts.contains(&root) {
                        return Err(wrong);
                    }
                    (record(root, writable), vector(element, access))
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
                    (record(parent, parent_access), record(child, access))
                }
                ExternalEffect::LengthPositive { element } => {
                    (vector(element, readonly), Type::Bool)
                }
                ExternalEffect::RemoveFirst { element } => {
                    (vector(element, writable), record(element, readonly))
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
                    (record(row, readonly), Type::Unit)
                }
            };
            if host.parameters != [parameter] || host.result != result {
                return Err(wrong);
            }
        }
        Ok(())
    }
}
