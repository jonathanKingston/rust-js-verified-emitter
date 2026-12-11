//! Typed host imports: whole-module foreign functions with a scalar wire ABI.
//!
//! A host import names an ES module specifier and an exported binding. Its
//! signature uses only the scalar host contracts shared with the default
//! emitter's checked boundary (`u32`, `bool` and `unit`). Text, optional text
//! and `Result` contracts need Core strings and tagged unions first.
use crate::{Type, UInt, Value};
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct HostId(pub usize);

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

/// Reference-interpreter host. The interpreter checks every returned value
/// against the import's declared result before the program observes it.
pub trait Host {
    fn call(&mut self, import: HostId, arguments: &[Value]) -> Result<Value, HostError>;
}

/// A host-raised exception. The interpreter propagates it unchanged.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostError(pub String);
