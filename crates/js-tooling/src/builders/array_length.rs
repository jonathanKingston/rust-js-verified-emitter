//! Select how a freshly observed array length reaches a comparison.
//! The original public builders use the ordinary JavaScript observation.
use super::{
    Binary, BuildError, Expr, ModuleBuilder, NumberAdmission, NumericIndex, Stmt, StmtKind, Symbol,
    WireArrayOperation,
};

/// The optional helper is a module-owned binding, never an arbitrary callee.
/// The target width bounds a checked numeric length. A proxy can report
/// more than u32::MAX on a wide target, even with a u32 loop cursor.
#[derive(Debug, Clone, Default)]
pub struct ArrayLength(Option<Symbol>);

impl ArrayLength {
    pub fn checked(module: &mut ModuleBuilder) -> Result<(Self, Stmt), BuildError> {
        Self::bounded(module, NumberAdmission::SafeUsize64)
    }

    pub fn checked32(module: &mut ModuleBuilder) -> Result<(Self, Stmt), BuildError> {
        Self::bounded(module, NumberAdmission::Usize32)
    }

    fn bounded(
        module: &mut ModuleBuilder,
        admission: NumberAdmission,
    ) -> Result<(Self, Stmt), BuildError> {
        let guard = module.symbol("check_length")?;
        let value = module.symbol("length")?;
        let read = || Expr::local(&value);
        let predicate = Expr::logical_and(
            Expr::logical_and(
                Expr::is_integer(read()),
                Expr::binary(Binary::GreaterEqual, read(), Expr::number(0)?),
            ),
            Expr::binary(
                Binary::LessEqual,
                read(),
                Expr::number(admission.maximum())?,
            ),
        );
        let helper = Stmt::function(
            &guard,
            vec![value.clone()],
            vec![Stmt::check_rust_value(predicate), Stmt::return_(read())],
        );
        Ok((Self(Some(guard)), helper))
    }

    pub fn is_checked(&self) -> bool {
        self.0.is_some()
    }

    pub fn read(&self, array: &Symbol) -> Expr {
        self.check(Expr::byte_slice_length(array))
    }

    pub fn check(&self, length: Expr) -> Expr {
        match &self.0 {
            Some(guard) => Expr::call(Expr::local(guard), vec![length]),
            None => length,
        }
    }

    pub fn index(&self, destination: &Symbol, array: &Symbol, index: &Symbol) -> Stmt {
        self.access(destination, array, index, WireArrayOperation::Read)
    }

    pub fn remove(&self, destination: &Symbol, array: &Symbol, index: &Symbol) -> Stmt {
        self.access(destination, array, index, WireArrayOperation::Remove)
    }

    fn access(
        &self,
        destination: &Symbol,
        array: &Symbol,
        index: &Symbol,
        op: WireArrayOperation,
    ) -> Stmt {
        Stmt(StmtKind::CheckedWireArray(
            destination.clone(),
            array.clone(),
            index.clone(),
            op,
            self.read(array),
        ))
    }

    pub(crate) fn each(&self, array: &Symbol, index: &NumericIndex, body: Vec<Stmt>) -> Stmt {
        Stmt(StmtKind::ForEachIndex(
            self.read(array),
            index.clone(),
            body,
        ))
    }
}
