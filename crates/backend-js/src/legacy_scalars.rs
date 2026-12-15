//! Explicit native ESM contract for the legacy four-name u32 provider.
use super::*;

/// The caller opts into executing ./scalar.mjs. The provider is trusted to
/// implement the original operations. No specifier or symbol comes from LLBC.
pub fn lower_unit_with_legacy_scalars(
    unit: &core_ir::CompilationUnit,
) -> Result<GeneratedModule, LoweringError> {
    let [function] = unit.functions() else {
        return Err(LoweringError::UnsupportedSignature);
    };
    let ir = function.ir();
    if unit.boundary() != core_ir::Boundary::CheckedRustScalars
        || !unit.host_capabilities().is_empty()
        || unit.exports().len() != 1
        || !ir
            .parameters
            .iter()
            .chain([&ir.result])
            .all(|t| matches!(t, Type::UInt(UInt::U32) | Type::Bool))
    {
        return Err(LoweringError::UnsupportedSignature);
    }
    // Exclude calls, loops and alternate lowering paths. Never introduce a
    // module dependency for a function with no legacy scalar operation.
    let mut needed = false;
    for (index, block) in ir.blocks.iter().enumerate() {
        match &block.terminator {
            Terminator::Return(_) => {}
            Terminator::Jump(edge) if edge.target.0 > index => {}
            Terminator::Branch { yes, no, .. } if yes.target.0 > index && no.target.0 > index => {}
            _ => return Err(LoweringError::UnsupportedControlFlow),
        }
        for i in &block.instructions {
            match i.operation {
                Operation::Binary {
                    ty: UInt::U32,
                    op: Arithmetic::Add | Arithmetic::Sub,
                    overflow: Overflow::Checked,
                    ..
                }
                | Operation::Compare {
                    ty: Type::UInt(UInt::U32),
                    op: Comparison::Less | Comparison::Greater,
                    ..
                } => needed = true,
                Operation::Copy(_)
                | Operation::Not(_)
                | Operation::Literal(Value::Bool(_) | Value::UInt { ty: UInt::U32, .. }) => {}
                _ => return Err(LoweringError::UnsupportedOperation(i.result)),
            }
        }
    }
    if !needed {
        return Err(LoweringError::UnsupportedSignature);
    }
    lower_unit_with_targets(
        unit,
        host_imports::PrimitiveImports::LegacyScalar,
        &[],
        None,
        None,
        ByteReads::CheckEveryRead,
    )
}

pub(super) struct Provider {
    pub add: Symbol,
    pub sub: Symbol,
    pub lt: Symbol,
    pub gt: Symbol,
}

impl Provider {
    pub(super) fn bind(m: &mut ModuleBuilder) -> Result<Self, LoweringError> {
        // Even unused names must link before the provider initializer runs.
        Ok(Self {
            add: m.import("./scalar.mjs", "addU32", "add")?,
            sub: m.import("./scalar.mjs", "subU32", "sub")?,
            lt: m.import("./scalar.mjs", "ltU32", "lt")?,
            gt: m.import("./scalar.mjs", "gtU32", "gt")?,
        })
    }
}
