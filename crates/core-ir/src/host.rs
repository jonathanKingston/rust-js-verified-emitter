//! Typed host operations in the reference interpreter. Target bindings and
//! public validation remain the responsibility of the selected backend.
use crate::{
    EnumLayout, ExecutionError, ExternalAbi, Operation, PointerWidth, RecordId, RecordLayout, Trap,
    Type, UInt, ValidationError, Value, ValueId, check_type, records,
};
use std::collections::{BTreeMap, BTreeSet};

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

    fn wire_vector_length(&mut self, _element: RecordId, _token: u64) -> Result<u64, HostFailure> {
        Err(HostFailure {
            message: "host does not provide wire vector lengths".into(),
        })
    }

    fn wire_vector_element(
        &mut self,
        _element: RecordId,
        _token: u64,
        _index: u64,
    ) -> Result<u64, HostFailure> {
        Err(HostFailure {
            message: "host does not provide wire vector elements".into(),
        })
    }
}

pub(crate) fn validate_capabilities(
    capabilities: &[HostCapability],
    records: &[RecordLayout],
    enums: &[EnumLayout],
    external: Option<&ExternalAbi>,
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
            if matches!(ty, Type::ByteSlice | Type::RecordRef { .. })
                || matches!(ty, Type::External(_))
                    && external.is_none_or(|abi| abi.effect(capability).is_none())
            {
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

pub(crate) fn evaluate_wire_vector(
    operation: &Operation,
    values: &BTreeMap<ValueId, Value>,
    profile: PointerWidth,
    context: Option<&mut HostContext<'_>>,
) -> Option<Result<Value, ExecutionError>> {
    let (vector, index) = match *operation {
        Operation::WireVectorLength(vector) => (vector, None),
        Operation::WireVectorIndex { vector, index } => (vector, Some(index)),
        _ => return None,
    };
    Some((|| {
        let context = context.ok_or(ExecutionError::WireHostContextRequired)?;
        let Value::WireVector { element, token } = values[&vector] else {
            unreachable!("validated wire vector");
        };
        let length = context
            .host
            .wire_vector_length(element, token)
            .map_err(ExecutionError::WireObservation)?;
        if u128::from(length) >= UInt::Usize.modulus(profile) {
            return Err(ExecutionError::WireLengthOutOfRange);
        }
        let Some(index) = index else {
            return Ok(Value::UInt {
                ty: UInt::Usize,
                value: length,
            });
        };
        let Value::UInt { value: index, .. } = values[&index] else {
            unreachable!("validated usize wire index");
        };
        if index >= length {
            return Err(ExecutionError::Trap(Trap::IndexOutOfBounds));
        }
        let item = context
            .host
            .wire_vector_element(element, token, index)
            .map_err(ExecutionError::WireObservation)?;
        Ok(Value::WireRecord {
            record: element,
            token: item,
        })
    })())
}
