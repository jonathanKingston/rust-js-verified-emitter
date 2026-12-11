//! Typed host operations in the reference interpreter. Target bindings and
//! public validation remain the responsibility of the selected backend.
use crate::{
    EnumLayout, ExecutionError, PointerWidth, RecordLayout, Type, UInt, ValidationError, Value,
    check_type, records,
};
use std::{collections::BTreeSet, fmt};

pub use HostCapabilityId as HostId;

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
    UnsupportedArray(HostCapabilityId),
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
            if matches!(ty, Type::Array { .. }) {
                return Err(HostCapabilityError::UnsupportedArray(capability));
            }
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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostImport {
    /// ES module specifier, for example `./dom-checked.mjs`.
    pub module: String,
    /// The exported binding imported from that module.
    pub name: String,
    pub parameters: Vec<Type>,
    pub result: Type,
}

impl HostImport {
    pub fn capability(&self) -> HostCapability {
        HostCapability {
            name: format!("{}:{}{}", self.module.len(), self.module, self.name),
            parameters: self.parameters.clone(),
            result: self.result,
        }
    }

    /// Admit one host contract signature, in the default emitter's contract
    /// spelling (`["u32","bool"], "unit"`). Contracts outside the scalar host
    /// ABI refuse with the Core capability they still depend on.
    pub fn from_contract(
        module: &str,
        name: &str,
        parameters: &[&str],
        result: &str,
    ) -> Result<Self, ContractError> {
        let parameters = parameters
            .iter()
            .map(|contract| contract_type(contract, false))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            module: module.into(),
            name: name.into(),
            parameters,
            result: contract_type(result, true)?,
        })
    }
}

/// Map one host contract to a Core wire type.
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

/// Why a host contract is not yet admitted by Core.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContractError {
    /// `text` needs Core owned/borrowed strings.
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

/// Whether a type may cross the scalar host ABI in the given position.
pub(crate) fn host_type(ty: Type, result: bool) -> bool {
    matches!(ty, Type::UInt(UInt::U32) | Type::Bool) || (result && ty == Type::Unit)
}
