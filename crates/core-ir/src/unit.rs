//! Frontend-independent scalar module boundary. Backends own target admission.
use crate::{Type, ValidatedFunction};
use std::collections::BTreeSet;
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
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnitError {
    NoFunctions,
    NoExports,
    UnknownFunction(FunctionId),
    DuplicateExport(String),
    EmptyExport,
}
impl std::fmt::Display for UnitError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for UnitError {}
impl CompilationUnit {
    pub fn new(
        functions: Vec<ValidatedFunction>,
        exports: Vec<Export>,
        boundary: Boundary,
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
        Ok(Self {
            functions,
            exports,
            boundary,
        })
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
