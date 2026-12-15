//! Typed host operations in the reference interpreter. Target bindings and
//! public validation remain the responsibility of the selected backend.
use crate::{
    EnumLayout, ExecutionError, ExternalAbi, Operation, PointerWidth, RecordId, RecordLayout, Trap,
    Type, UInt, ValidationError, Value, ValueId, check_type, records,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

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

    /// Bind the checked, module-local target identity in the current host
    /// scope. Hosts without dispatch support refuse this effect by default.
    fn register_event(
        &mut self,
        _capability: &HostCapability,
        _target: crate::FunctionId,
    ) -> Result<Value, HostFailure> {
        Err(HostFailure {
            message: "host does not provide event registration".into(),
        })
    }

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
    pub external: Option<&'a ExternalAbi>,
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
        let value = match self.external.and_then(|abi| abi.effect(capability)) {
            Some(crate::ExternalEffect::RegisterEvent { target, .. }) => {
                self.host.register_event(entry, target)
            }
            _ => self.host.call(entry, arguments),
        }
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

impl HostCapability {
    /// Admit one host contract signature in the default emitter's contract
    /// spelling (`["u32","bool"], "unit"`), the same strings
    /// `webidl-dom-bindgen` writes to `dom-idl-signatures.json`. This mapping
    /// covers the scalar host ABI; other contracts refuse with the Core
    /// capability their generated checked member still depends on.
    pub fn from_contract(
        name: &str,
        parameters: &[&str],
        result: &str,
    ) -> Result<Self, ContractError> {
        let parameters = parameters
            .iter()
            .map(|contract| contract_type(contract, false))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            name: name.into(),
            parameters,
            result: contract_type(result, true)?,
        })
    }
}

/// Map one host contract to a Core type.
fn contract_type(contract: &str, result: bool) -> Result<Type, ContractError> {
    Ok(match contract {
        "u32" => Type::UInt(UInt::U32),
        "bool" => Type::Bool,
        // Unit arguments stay rejected, matching the public export boundary.
        "unit" if result => Type::Unit,
        "text" => return Err(ContractError::NeedsText(contract.into())),
        "i32" | "f64" => return Err(ContractError::NeedsNumber(contract.into())),
        _ if contract.starts_with('?') => {
            return Err(ContractError::NeedsOption(contract.into()));
        }
        _ if contract.starts_with("result(") => {
            return Err(ContractError::NeedsResult(contract.into()));
        }
        _ => return Err(ContractError::Unsupported(contract.into())),
    })
}

/// Why a host contract is not yet admitted by the scalar contract mapping.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContractError {
    /// `text` needs a checked text contract for Core strings.
    NeedsText(String),
    /// `i32`/`f64` need Core signed integers and floats.
    NeedsNumber(String),
    /// `?T` needs Core Option layouts.
    NeedsOption(String),
    /// `result(T,E)` needs Core tagged unions (and text for `DomError`).
    NeedsResult(String),
    Unsupported(String),
}
impl fmt::Display for ContractError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NeedsText(c) => write!(f, "host contract {c:?} needs Core strings"),
            Self::NeedsNumber(c) => {
                write!(
                    f,
                    "host contract {c:?} needs Core signed integers and floats"
                )
            }
            Self::NeedsOption(c) => write!(f, "host contract {c:?} needs Core Option layouts"),
            Self::NeedsResult(c) => write!(
                f,
                "host contract {c:?} needs Core tagged unions and strings"
            ),
            Self::Unsupported(c) => write!(f, "unknown host contract {c:?}"),
        }
    }
}
impl std::error::Error for ContractError {}
