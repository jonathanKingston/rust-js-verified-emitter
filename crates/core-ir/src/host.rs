//! Typed host operations in the reference interpreter. Target bindings and
//! public validation remain the responsibility of the selected backend.
use crate::{
    EnumLayout, ExecutionError, PointerWidth, RecordLayout, Type, ValidationError, Value,
    check_type, records,
};
use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HostCapabilityId(pub usize);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostCapability {
    pub name: String,
    pub parameters: Vec<Type>,
    pub result: Type,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HostCapabilityError {
    EmptyName(HostCapabilityId),
    DuplicateName(String),
    BorrowedStorage {
        capability: HostCapabilityId,
        ty: Type,
    },
    InvalidType {
        capability: HostCapabilityId,
        error: ValidationError,
    },
}

/// The reference host can report a failure distinct from a Rust trap or an
/// integrity error in the host's declared result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostFailure {
    pub message: String,
}
pub trait Host {
    fn call(
        &mut self,
        capability: &HostCapability,
        arguments: &[Value],
    ) -> Result<Value, HostFailure>;
}

pub(crate) fn validate_capabilities(
    capabilities: &[HostCapability],
    records: &[RecordLayout],
    enums: &[EnumLayout],
) -> Result<(), HostCapabilityError> {
    let mut names = BTreeSet::new();
    for (index, entry) in capabilities.iter().enumerate() {
        let capability = HostCapabilityId(index);
        if entry.name.is_empty() {
            return Err(HostCapabilityError::EmptyName(capability));
        }
        if !names.insert(&entry.name) {
            return Err(HostCapabilityError::DuplicateName(entry.name.clone()));
        }
        for &ty in entry
            .parameters
            .iter()
            .chain(std::iter::once(&entry.result))
        {
            if matches!(ty, Type::ByteSlice | Type::RecordRef { .. }) {
                return Err(HostCapabilityError::BorrowedStorage { capability, ty });
            }
            check_type(ty, records, enums)
                .map_err(|error| HostCapabilityError::InvalidType { capability, error })?;
        }
    }
    Ok(())
}

pub(crate) struct HostContext<'a> {
    pub capabilities: &'a [HostCapability],
    pub host: &'a mut dyn Host,
}
impl HostContext<'_> {
    pub(crate) fn invoke(
        &mut self,
        capability: HostCapabilityId,
        arguments: &[Value],
        records: &[RecordLayout],
        enums: &[EnumLayout],
        profile: PointerWidth,
    ) -> Result<Value, ExecutionError> {
        let entry = &self.capabilities[capability.0];
        let value = self
            .host
            .call(entry, arguments)
            .map_err(|error| ExecutionError::HostFailure { capability, error })?;
        match records::check_value(&value, entry.result, records, enums, profile) {
            Ok(()) => Ok(value),
            Err(records::ValueError::Shape) => Err(ExecutionError::HostResultShape(capability)),
            Err(records::ValueError::Range) => {
                Err(ExecutionError::HostResultOutOfRange(capability))
            }
        }
    }
}
