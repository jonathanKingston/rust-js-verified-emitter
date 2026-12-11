//! Frontend-independent scalar module boundary. Backends own target admission.
use crate::{EnumError, EnumLayout, RecordError, RecordLayout};
use crate::{
    ExecutionError, Function, Host, HostCapability, HostCapabilityError, HostId, HostImport,
    PointerWidth, Signature, Type, ValidatedFunction, ValidationError, Value, host,
};
use std::{collections::BTreeSet, sync::Arc};
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FunctionId(pub usize);
/// Primitive scalar arguments are checked without coercion; panics use the Rust
/// panic ABI. JS preserves admitted negative zero, matching the legacy boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Boundary {
    CheckedRustScalars,
}
#[derive(Debug, Clone)]
pub struct Export {
    pub name: String,
    pub function: FunctionId,
}
#[derive(Debug)]
pub struct CompilationUnit {
    functions: Vec<ValidatedFunction>,
    exports: Vec<Export>,
    boundary: Boundary,
    records: Arc<[RecordLayout]>,
    enums: Arc<[EnumLayout]>,
    capabilities: Vec<HostCapability>,
    scalar_host_bindings: Vec<(String, String)>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnitError {
    Records(RecordError),
    Enums(EnumError),
    Host(HostCapabilityError),
    RequiresRawValidation(FunctionId),
    Function {
        function: FunctionId,
        error: ValidationError,
    },
    MixedPointerProfile {
        function: FunctionId,
        expected: PointerWidth,
        actual: PointerWidth,
    },
    NoFunctions,
    NoExports,
    UnknownFunction(FunctionId),
    DuplicateExport(String),
    EmptyExport,
    /// Host module specifiers and binding names must be non-empty, and one
    /// (module, name) pair is imported at most once.
    InvalidHostImport(crate::HostId),
}
impl std::fmt::Display for UnitError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for UnitError {}
impl CompilationUnit {
    /// Validate a closed call graph against signatures derived from these exact
    /// raw functions. All members use one explicit pointer-width profile.
    pub fn validate(
        functions: Vec<Function>,
        exports: Vec<Export>,
        boundary: Boundary,
        profile: PointerWidth,
    ) -> Result<Self, UnitError> {
        Self::validate_with_records(functions, exports, boundary, profile, vec![])
    }
    pub fn validate_with_records(
        functions: Vec<Function>,
        exports: Vec<Export>,
        boundary: Boundary,
        profile: PointerWidth,
        records: Vec<RecordLayout>,
    ) -> Result<Self, UnitError> {
        Self::validate_with_layouts(functions, exports, boundary, profile, records, vec![])
    }
    pub fn validate_with_layouts(
        functions: Vec<Function>,
        exports: Vec<Export>,
        boundary: Boundary,
        profile: PointerWidth,
        records: Vec<RecordLayout>,
        enums: Vec<EnumLayout>,
    ) -> Result<Self, UnitError> {
        Self::validate_with_hosts(
            functions,
            exports,
            boundary,
            profile,
            records,
            enums,
            vec![],
        )
    }
    pub fn validate_with_hosts(
        functions: Vec<Function>,
        exports: Vec<Export>,
        boundary: Boundary,
        profile: PointerWidth,
        records: Vec<RecordLayout>,
        enums: Vec<EnumLayout>,
        capabilities: Vec<HostCapability>,
    ) -> Result<Self, UnitError> {
        crate::enums::validate_layouts(&enums, &records).map_err(UnitError::Enums)?;
        let enums: Arc<[EnumLayout]> = enums.into();
        crate::records::validate_layouts(&records).map_err(UnitError::Records)?;
        let records: Arc<[RecordLayout]> = records.into();
        host::validate_capabilities(&capabilities, &records, &enums).map_err(UnitError::Host)?;
        let signatures: Vec<_> = functions
            .iter()
            .map(|f| Signature {
                parameters: f.parameters.clone(),
                result: f.result,
            })
            .collect();
        let functions = functions
            .into_iter()
            .enumerate()
            .map(|(index, f)| {
                f.validate_in(profile, &signatures, &records, &enums, &capabilities)
                    .map_err(|error| UnitError::Function {
                        function: FunctionId(index),
                        error,
                    })
            })
            .collect::<Result<Vec<_>, _>>()?;
        Self::assemble(functions, exports, boundary, capabilities)
    }
    /// Validate the generated scalar-host ABI before selecting JS imports.
    pub fn validate_with_scalar_host_imports(
        functions: Vec<Function>,
        exports: Vec<Export>,
        boundary: Boundary,
        profile: PointerWidth,
        records: Vec<RecordLayout>,
        imports: &[HostImport],
    ) -> Result<Self, UnitError> {
        let mut seen = BTreeSet::new();
        let mut capabilities = Vec::with_capacity(imports.len());
        for (index, import) in imports.iter().enumerate() {
            if import.module.is_empty()
                || import.name.is_empty()
                || !seen.insert((import.module.as_str(), import.name.as_str()))
                || !import
                    .parameters
                    .iter()
                    .all(|ty| host::host_type(*ty, false))
                || !host::host_type(import.result, true)
            {
                return Err(UnitError::InvalidHostImport(HostId(index)));
            }
            capabilities.push(import.capability());
        }
        let mut unit = Self::validate_with_hosts(
            functions,
            exports,
            boundary,
            profile,
            records,
            vec![],
            capabilities,
        )?;
        unit.scalar_host_bindings = imports
            .iter()
            .map(|import| (import.module.clone(), import.name.clone()))
            .collect();
        Ok(unit)
    }

    pub fn scalar_host_bindings(&self) -> &[(String, String)] {
        &self.scalar_host_bindings
    }

    /// An explicit reference-interpreter budget, not an emitted JavaScript limit.
    /// Each instruction (including calls) and terminator consumes one step.
    pub fn execute(
        &self,
        function: FunctionId,
        arguments: &[Value],
        fuel: usize,
    ) -> Result<Value, ExecutionError> {
        let mut storage = self.record_storage();
        self.execute_in_storage(function, arguments, fuel, &mut storage)
    }
    /// Execute with a reference host for this unit's imports. Each returned
    /// value is checked against its import's declared result type.
    pub fn execute_with_host(
        &self,
        function: FunctionId,
        arguments: &[Value],
        fuel: usize,
        host: &mut dyn Host,
    ) -> Result<Value, ExecutionError> {
        let mut storage = self.record_storage();
        self.execute_with_host_and_storage(function, arguments, fuel, &mut storage, host)
    }
    /// Ordered writes remain in this caller-owned context after any execution error.
    pub fn execute_in_storage(
        &self,
        function: FunctionId,
        arguments: &[Value],
        fuel: usize,
        storage: &mut crate::RecordStorage,
    ) -> Result<Value, ExecutionError> {
        self.execute_in_context(function, arguments, fuel, storage, None)
    }
    /// Invoke a typed reference host. Earlier storage writes remain committed
    /// if the host call or its result check fails.
    pub fn execute_with_host_and_storage(
        &self,
        function: FunctionId,
        arguments: &[Value],
        fuel: usize,
        storage: &mut crate::RecordStorage,
        host: &mut dyn Host,
    ) -> Result<Value, ExecutionError> {
        let context = host::HostContext {
            capabilities: &self.capabilities,
            host,
        };
        self.execute_in_context(function, arguments, fuel, storage, Some(context))
    }
    fn execute_in_context(
        &self,
        function: FunctionId,
        arguments: &[Value],
        fuel: usize,
        storage: &mut crate::RecordStorage,
        host: Option<host::HostContext<'_>>,
    ) -> Result<Value, ExecutionError> {
        if !storage.is_for(&self.records, &self.enums, self.profile()) {
            return Err(ExecutionError::StorageContextMismatch);
        }
        self.functions
            .get(function.0)
            .ok_or(ExecutionError::UnknownFunction(function))?
            .execute_in(
                arguments,
                Some(&self.functions),
                Some(fuel),
                Some(storage),
                host,
            )
    }
    pub fn new(
        functions: Vec<ValidatedFunction>,
        exports: Vec<Export>,
        boundary: Boundary,
    ) -> Result<Self, UnitError> {
        if let Some(index) = functions.iter().position(|f| {
            if !f.records.is_empty() || !f.enums.is_empty() {
                return true;
            }
            f.ir().blocks.iter().any(|b| {
                b.instructions.iter().any(|i| {
                    matches!(
                        i.operation,
                        crate::Operation::Call { .. } | crate::Operation::HostCall { .. }
                    )
                })
            })
        }) {
            return Err(UnitError::RequiresRawValidation(FunctionId(index)));
        }
        Self::assemble(functions, exports, boundary, vec![])
    }
    fn assemble(
        functions: Vec<ValidatedFunction>,
        exports: Vec<Export>,
        boundary: Boundary,
        capabilities: Vec<HostCapability>,
    ) -> Result<Self, UnitError> {
        if functions.is_empty() {
            return Err(UnitError::NoFunctions);
        }
        if exports.is_empty() {
            return Err(UnitError::NoExports);
        }
        let mut names = BTreeSet::new();
        for e in &exports {
            if e.function.0 >= functions.len() {
                return Err(UnitError::UnknownFunction(e.function));
            }
            if e.name.is_empty() {
                return Err(UnitError::EmptyExport);
            }
            if !names.insert(e.name.clone()) {
                return Err(UnitError::DuplicateExport(e.name.clone()));
            }
        }
        let profile = functions[0].profile();
        for (index, function) in functions.iter().enumerate().skip(1) {
            if function.profile() != profile {
                return Err(UnitError::MixedPointerProfile {
                    function: FunctionId(index),
                    expected: profile,
                    actual: function.profile(),
                });
            }
        }
        let records = Arc::clone(&functions[0].records);
        let enums = Arc::clone(&functions[0].enums);
        Ok(Self {
            functions,
            exports,
            boundary,
            records,
            enums,
            capabilities,
            scalar_host_bindings: vec![],
        })
    }
    /// All admitted members use this one explicit target pointer width.
    pub fn profile(&self) -> PointerWidth {
        self.functions[0].profile()
    }
    /// Create a fresh typed storage context. Handles are internal interpreter
    /// identities, not a new public JavaScript boundary requirement.
    pub fn record_storage(&self) -> crate::RecordStorage {
        crate::RecordStorage::new(
            Arc::clone(&self.records),
            Arc::clone(&self.enums),
            self.profile(),
        )
    }
    pub fn records(&self) -> &[RecordLayout] {
        &self.records
    }
    pub fn enums(&self) -> &[EnumLayout] {
        &self.enums
    }
    pub fn host_capabilities(&self) -> &[HostCapability] {
        &self.capabilities
    }
    pub fn functions(&self) -> &[ValidatedFunction] {
        &self.functions
    }
    pub fn exports(&self) -> &[Export] {
        &self.exports
    }
    pub fn boundary(&self) -> Boundary {
        self.boundary
    }
    pub fn signature(&self, id: FunctionId) -> Option<(&[Type], Type)> {
        self.functions
            .get(id.0)
            .map(|f| (f.ir().parameters.as_slice(), f.ir().result))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn record_handles_cannot_be_repackaged_without_their_layout_context() {
        let raw = Function {
            parameters: vec![Type::Record(crate::RecordId(0))],
            result: Type::Record(crate::RecordId(0)),
            blocks: vec![crate::Block {
                parameters: vec![(crate::ValueId(0), Type::Record(crate::RecordId(0)))],
                instructions: vec![],
                terminator: crate::Terminator::Return(crate::ValueId(0)),
            }],
        };
        let exports = vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }];
        let unit = CompilationUnit::validate_with_records(
            vec![raw],
            exports.clone(),
            Boundary::CheckedRustScalars,
            PointerWidth::Bits64,
            vec![crate::RecordLayout { fields: vec![] }],
        )
        .unwrap();
        assert!(matches!(
            CompilationUnit::new(unit.functions, exports, Boundary::CheckedRustScalars),
            Err(UnitError::RequiresRawValidation(FunctionId(0)))
        ));
    }
    #[test]
    fn called_handles_cannot_be_repackaged_under_a_different_context() {
        let raw = Function {
            parameters: vec![],
            result: Type::Unit,
            blocks: vec![crate::Block {
                parameters: vec![],
                instructions: vec![crate::Instruction {
                    result: crate::ValueId(0),
                    operation: crate::Operation::Call {
                        function: FunctionId(0),
                        arguments: vec![],
                    },
                }],
                terminator: crate::Terminator::Return(crate::ValueId(0)),
            }],
        };
        let exports = vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }];
        let unit = CompilationUnit::validate(
            vec![raw],
            exports.clone(),
            Boundary::CheckedRustScalars,
            PointerWidth::Bits64,
        )
        .unwrap();
        assert!(matches!(
            CompilationUnit::new(unit.functions, exports, Boundary::CheckedRustScalars),
            Err(UnitError::RequiresRawValidation(FunctionId(0)))
        ));
    }
    #[test]
    fn host_units_cannot_be_repackaged_without_their_import_table() {
        let raw = Function {
            parameters: vec![],
            result: Type::Unit,
            blocks: vec![crate::Block {
                parameters: vec![],
                instructions: vec![crate::Instruction {
                    result: crate::ValueId(0),
                    operation: crate::Operation::HostCall {
                        capability: crate::HostId(0),
                        arguments: vec![],
                    },
                }],
                terminator: crate::Terminator::Return(crate::ValueId(0)),
            }],
        };
        let exports = vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }];
        let unit = CompilationUnit::validate_with_scalar_host_imports(
            vec![raw],
            exports.clone(),
            Boundary::CheckedRustScalars,
            PointerWidth::Bits64,
            vec![],
            &[HostImport::from_contract("./host.mjs", "tick", &[], "unit").unwrap()],
        )
        .unwrap();
        assert!(matches!(
            CompilationUnit::new(unit.functions, exports, Boundary::CheckedRustScalars),
            Err(UnitError::RequiresRawValidation(FunctionId(0)))
        ));
    }
}
