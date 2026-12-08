//! Initial Core IR → restricted builders → Oxc backend. Not used by production.
//! Generated exports have a private typed ABI: callers supply the exact arity of
//! canonical u32 Numbers. This crate does not implement hostile-input admission.
use core_ir::{
    Arithmetic, Operation, Overflow, Terminator, Type, UInt, ValidatedFunction, Value, ValueId,
};
use js_tooling::{Binary, BuildError, Expr, GeneratedModule, ModuleBuilder, Stmt, Symbol};
use std::{collections::BTreeMap, fmt};

/// Private generated-core overflow token; not the production public panic ABI.
pub const OVERFLOW_TRAP: &str = "CoreIR.Overflow";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LoweringError {
    UnsupportedSignature,
    UnsupportedControlFlow,
    UnsupportedOperation(ValueId),
    Construction(BuildError),
}
impl From<BuildError> for LoweringError {
    fn from(error: BuildError) -> Self {
        Self::Construction(error)
    }
}
impl fmt::Display for LoweringError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for LoweringError {}

/// Lower one straight-line validated function with u32 signature and only u32
/// literals, copies and checked additions. Refuse all other operations/control,
/// including unused instructions and unreachable blocks. Never remove a trap.
pub fn lower_checked_u32_add(
    function: &ValidatedFunction,
    export_name: &str,
) -> Result<GeneratedModule, LoweringError> {
    let ir = function.ir();
    if ir.result != Type::UInt(UInt::U32)
        || ir.parameters.iter().any(|ty| *ty != Type::UInt(UInt::U32))
    {
        return Err(LoweringError::UnsupportedSignature);
    }
    if ir.blocks.len() != 1 || !matches!(ir.blocks[0].terminator, Terminator::Return(_)) {
        return Err(LoweringError::UnsupportedControlFlow);
    }
    let block = &ir.blocks[0];
    let mut uses_add = false;
    for instruction in &block.instructions {
        match instruction.operation {
            Operation::Literal(Value::UInt { ty: UInt::U32, .. }) | Operation::Copy(_) => {}
            Operation::Binary {
                ty: UInt::U32,
                op: Arithmetic::Add,
                overflow: Overflow::Checked,
                ..
            } => uses_add = true,
            _ => return Err(LoweringError::UnsupportedOperation(instruction.result)),
        }
    }
    let mut module = ModuleBuilder::new();
    let mut declarations = vec![];
    let helper = if uses_add {
        let name = module.symbol("checkedAddU32")?;
        declarations.push(add_helper(&mut module, &name)?);
        Some(name)
    } else {
        None
    };
    let entry = module.symbol("entry")?;
    let mut values = BTreeMap::new();
    let mut parameters = vec![];
    for &(id, _) in &block.parameters {
        let symbol = module.symbol("argument")?;
        values.insert(id, symbol.clone());
        parameters.push(symbol);
    }
    let mut body = vec![];
    for instruction in &block.instructions {
        let expression = match instruction.operation {
            Operation::Literal(Value::UInt { value, .. }) => Expr::number(value)?,
            Operation::Copy(id) => Expr::local(&values[&id]),
            Operation::Binary { left, right, .. } => Expr::call(
                Expr::local(helper.as_ref().expect("admitted add has a helper")),
                vec![Expr::local(&values[&left]), Expr::local(&values[&right])],
            ),
            _ => unreachable!("all operations admitted before construction"),
        };
        let symbol = module.symbol("value")?;
        body.push(Stmt::constant(&symbol, expression));
        values.insert(instruction.result, symbol);
    }
    let Terminator::Return(result) = block.terminator else {
        unreachable!("return admitted above")
    };
    body.push(Stmt::return_(Expr::local(&values[&result])));
    declarations.push(Stmt::function(&entry, parameters, body));
    Ok(module.finish(declarations, vec![(export_name.into(), entry)])?)
}

fn add_helper(module: &mut ModuleBuilder, name: &Symbol) -> Result<Stmt, BuildError> {
    let left = module.symbol("left")?;
    let right = module.symbol("right")?;
    let sum = module.symbol("sum")?;
    Ok(Stmt::function(
        name,
        vec![left.clone(), right.clone()],
        vec![
            Stmt::constant(
                &sum,
                Expr::binary(Binary::Add, Expr::local(&left), Expr::local(&right)),
            ),
            Stmt::if_else(
                Expr::binary(
                    Binary::Greater,
                    Expr::local(&sum),
                    Expr::number(u64::from(u32::MAX))?,
                ),
                vec![Stmt::throw(Expr::string(OVERFLOW_TRAP))],
                vec![],
            ),
            Stmt::return_(Expr::local(&sum)),
        ],
    ))
}
