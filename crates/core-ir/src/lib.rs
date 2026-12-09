//! Typed scalar Core IR, structural validator and exact reference interpreter.
//! No frontend, JavaScript lowering, heap, calls or loops are admitted yet.
#![doc = include_str!("../README.md")]

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PointerWidth {
    Bits32,
    Bits64,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UInt {
    U8,
    U32,
    Usize,
}
impl UInt {
    fn bits(self, profile: PointerWidth) -> u32 {
        match self {
            Self::U8 => 8,
            Self::U32 => 32,
            Self::Usize => match profile {
                PointerWidth::Bits32 => 32,
                PointerWidth::Bits64 => 64,
            },
        }
    }
    fn modulus(self, profile: PointerWidth) -> u128 {
        1u128 << self.bits(profile)
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Type {
    Unit,
    UInt(UInt),
    Bool,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Value {
    Unit,
    UInt { ty: UInt, value: u64 },
    Bool(bool),
}
impl Value {
    pub fn ty(self) -> Type {
        match self {
            Self::UInt { ty, .. } => Type::UInt(ty),
            Self::Bool(_) => Type::Bool,
            Self::Unit => Type::Unit,
        }
    }
    fn in_range(self, profile: PointerWidth) -> bool {
        match self {
            Self::UInt { ty, value } => u128::from(value) < ty.modulus(profile),
            Self::Bool(_) | Self::Unit => true,
        }
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct ValueId(pub usize);
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BlockId(pub usize);
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Arithmetic {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Overflow {
    Checked,
    Wrapping,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Comparison {
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Trap {
    Overflow,
    Underflow,
    DivisionByZero,
    Explicit,
}

#[derive(Debug, Clone)]
pub enum Operation {
    Literal(Value),
    Copy(ValueId),
    Not(ValueId),
    Binary {
        ty: UInt,
        op: Arithmetic,
        overflow: Overflow,
        left: ValueId,
        right: ValueId,
    },
    Compare {
        ty: Type,
        op: Comparison,
        left: ValueId,
        right: ValueId,
    },
    Cast {
        value: ValueId,
        target: UInt,
    },
}
#[derive(Debug, Clone)]
pub struct Instruction {
    pub result: ValueId,
    pub operation: Operation,
}
#[derive(Debug, Clone)]
pub struct Edge {
    pub target: BlockId,
    pub arguments: Vec<ValueId>,
}
#[derive(Debug, Clone)]
pub enum Terminator {
    Return(ValueId),
    Jump(Edge),
    Branch {
        condition: ValueId,
        yes: Edge,
        no: Edge,
    },
    Trap(Trap),
}
#[derive(Debug, Clone)]
pub struct Block {
    pub parameters: Vec<(ValueId, Type)>,
    pub instructions: Vec<Instruction>,
    pub terminator: Terminator,
}
#[derive(Debug, Clone)]
pub struct Function {
    pub parameters: Vec<Type>,
    pub result: Type,
    pub blocks: Vec<Block>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValidationError {
    NoEntry,
    EntrySignature,
    DuplicateValue(ValueId),
    UndefinedValue(ValueId),
    TypeMismatch {
        value: ValueId,
        expected: Type,
        actual: Type,
    },
    LiteralOutOfRange,
    InvalidComparison,
    InvalidCast,
    UnknownBlock(BlockId),
    NonForwardEdge {
        from: BlockId,
        to: BlockId,
    },
    EdgeArity,
}
impl fmt::Display for ValidationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for ValidationError {}

/// Immutable validated IR. Raw construction cannot enter the interpreter directly.
/// ```compile_fail
/// use core_ir::ValidatedFunction;
/// let forged = ValidatedFunction {};
/// ```
#[derive(Debug)]
pub struct ValidatedFunction {
    function: Function,
    profile: PointerWidth,
}
impl Function {
    /// Validate every block, including unreachable ones. IDs are globally unique,
    /// but operands are block-local: cross-block values must use edge arguments.
    /// Forward-only edges establish termination without interpreter fuel.
    pub fn validate(self, profile: PointerWidth) -> Result<ValidatedFunction, ValidationError> {
        let entry = self.blocks.first().ok_or(ValidationError::NoEntry)?;
        if entry
            .parameters
            .iter()
            .map(|(_, ty)| *ty)
            .collect::<Vec<_>>()
            != self.parameters
        {
            return Err(ValidationError::EntrySignature);
        }
        let mut defined = BTreeSet::new();
        for (index, block) in self.blocks.iter().enumerate() {
            let mut local = BTreeMap::new();
            for &(id, ty) in &block.parameters {
                bind(&mut defined, &mut local, id, ty)?;
            }
            for instruction in &block.instructions {
                let ty = operation_type(&instruction.operation, &local, profile)?;
                bind(&mut defined, &mut local, instruction.result, ty)?;
            }
            let edge = |edge: &Edge| -> Result<(), ValidationError> {
                let target = self
                    .blocks
                    .get(edge.target.0)
                    .ok_or(ValidationError::UnknownBlock(edge.target))?;
                if edge.target.0 <= index {
                    return Err(ValidationError::NonForwardEdge {
                        from: BlockId(index),
                        to: edge.target,
                    });
                }
                if edge.arguments.len() != target.parameters.len() {
                    return Err(ValidationError::EdgeArity);
                }
                for (&arg, &(_, ty)) in edge.arguments.iter().zip(&target.parameters) {
                    expect(&local, arg, ty)?;
                }
                Ok(())
            };
            match &block.terminator {
                Terminator::Return(value) => expect(&local, *value, self.result)?,
                Terminator::Jump(target) => edge(target)?,
                Terminator::Branch { condition, yes, no } => {
                    expect(&local, *condition, Type::Bool)?;
                    edge(yes)?;
                    edge(no)?;
                }
                Terminator::Trap(_) => {}
            }
        }
        Ok(ValidatedFunction {
            function: self,
            profile,
        })
    }
}
fn bind(
    defined: &mut BTreeSet<ValueId>,
    local: &mut BTreeMap<ValueId, Type>,
    id: ValueId,
    ty: Type,
) -> Result<(), ValidationError> {
    if !defined.insert(id) {
        return Err(ValidationError::DuplicateValue(id));
    }
    local.insert(id, ty);
    Ok(())
}
fn lookup(local: &BTreeMap<ValueId, Type>, id: ValueId) -> Result<Type, ValidationError> {
    local
        .get(&id)
        .copied()
        .ok_or(ValidationError::UndefinedValue(id))
}
fn expect(
    local: &BTreeMap<ValueId, Type>,
    id: ValueId,
    expected: Type,
) -> Result<(), ValidationError> {
    let actual = lookup(local, id)?;
    if actual != expected {
        return Err(ValidationError::TypeMismatch {
            value: id,
            expected,
            actual,
        });
    }
    Ok(())
}
fn operation_type(
    op: &Operation,
    local: &BTreeMap<ValueId, Type>,
    profile: PointerWidth,
) -> Result<Type, ValidationError> {
    Ok(match *op {
        Operation::Literal(value) => {
            if !value.in_range(profile) {
                return Err(ValidationError::LiteralOutOfRange);
            }
            value.ty()
        }
        Operation::Copy(id) => lookup(local, id)?,
        Operation::Not(id) => {
            expect(local, id, Type::Bool)?;
            Type::Bool
        }
        Operation::Binary {
            ty, left, right, ..
        } => {
            expect(local, left, Type::UInt(ty))?;
            expect(local, right, Type::UInt(ty))?;
            Type::UInt(ty)
        }
        Operation::Compare {
            ty,
            op,
            left,
            right,
        } => {
            if matches!(ty, Type::Bool | Type::Unit)
                && !matches!(op, Comparison::Equal | Comparison::NotEqual)
            {
                return Err(ValidationError::InvalidComparison);
            }
            expect(local, left, ty)?;
            expect(local, right, ty)?;
            Type::Bool
        }
        Operation::Cast { value, target } => {
            if !matches!(lookup(local, value)?, Type::UInt(_)) {
                return Err(ValidationError::InvalidCast);
            }
            Type::UInt(target)
        }
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExecutionError {
    ArgumentCount,
    ArgumentType {
        index: usize,
        expected: Type,
        actual: Type,
    },
    ArgumentOutOfRange {
        index: usize,
    },
    Trap(Trap),
}
impl fmt::Display for ExecutionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for ExecutionError {}
impl ValidatedFunction {
    /// Read-only validated IR for backend admission/lowering. Mutating a clone
    /// produces raw IR that must be validated again.
    /// ```compile_fail
    /// use core_ir::ValidatedFunction;
    /// fn mutate(f: &ValidatedFunction) { f.ir().blocks.clear(); }
    /// ```
    pub fn ir(&self) -> &Function {
        &self.function
    }
    pub fn profile(&self) -> PointerWidth {
        self.profile
    }
    pub fn execute(&self, arguments: &[Value]) -> Result<Value, ExecutionError> {
        if arguments.len() != self.function.parameters.len() {
            return Err(ExecutionError::ArgumentCount);
        }
        for (index, (&value, &expected)) in
            arguments.iter().zip(&self.function.parameters).enumerate()
        {
            if value.ty() != expected {
                return Err(ExecutionError::ArgumentType {
                    index,
                    expected,
                    actual: value.ty(),
                });
            }
            if !value.in_range(self.profile) {
                return Err(ExecutionError::ArgumentOutOfRange { index });
            }
        }
        let mut incoming = arguments.to_vec();
        let mut block_id = BlockId(0);
        loop {
            let block = &self.function.blocks[block_id.0];
            let mut values: BTreeMap<_, _> = block
                .parameters
                .iter()
                .map(|&(id, _)| id)
                .zip(incoming)
                .collect();
            for instruction in &block.instructions {
                let value = evaluate(&instruction.operation, &values, self.profile)
                    .map_err(ExecutionError::Trap)?;
                values.insert(instruction.result, value);
            }
            let edge = match &block.terminator {
                Terminator::Return(id) => return Ok(values[id]),
                Terminator::Trap(trap) => return Err(ExecutionError::Trap(*trap)),
                Terminator::Jump(edge) => edge,
                Terminator::Branch { condition, yes, no } => {
                    if boolean(values[condition]) {
                        yes
                    } else {
                        no
                    }
                }
            };
            // Save all argument values before replacing the block environment.
            incoming = edge.arguments.iter().map(|id| values[id]).collect();
            block_id = edge.target;
        }
    }
}
fn integer(value: Value) -> u128 {
    match value {
        Value::UInt { value, .. } => u128::from(value),
        Value::Bool(_) | Value::Unit => unreachable!("validated unsigned operand"),
    }
}
fn boolean(value: Value) -> bool {
    match value {
        Value::Bool(value) => value,
        Value::UInt { .. } | Value::Unit => unreachable!("validated Boolean operand"),
    }
}
fn evaluate(
    op: &Operation,
    values: &BTreeMap<ValueId, Value>,
    profile: PointerWidth,
) -> Result<Value, Trap> {
    Ok(match *op {
        Operation::Literal(value) => value,
        Operation::Copy(id) => values[&id],
        Operation::Not(id) => Value::Bool(!boolean(values[&id])),
        Operation::Cast { value, target } => Value::UInt {
            ty: target,
            value: (integer(values[&value]) % target.modulus(profile)) as u64,
        },
        Operation::Binary {
            ty,
            op,
            overflow,
            left,
            right,
        } => {
            let (a, b) = (integer(values[&left]), integer(values[&right]));
            let modulus = ty.modulus(profile);
            let n = match op {
                Arithmetic::Add => a + b,
                Arithmetic::Mul => a * b,
                Arithmetic::Sub => {
                    if a < b {
                        if overflow == Overflow::Checked {
                            return Err(Trap::Underflow);
                        }
                        a + modulus - b
                    } else {
                        a - b
                    }
                }
                Arithmetic::Div => {
                    if b == 0 {
                        return Err(Trap::DivisionByZero);
                    }
                    a / b
                }
                Arithmetic::Rem => {
                    if b == 0 {
                        return Err(Trap::DivisionByZero);
                    }
                    a % b
                }
            };
            if overflow == Overflow::Checked && n >= modulus {
                return Err(Trap::Overflow);
            }
            Value::UInt {
                ty,
                value: (n % modulus) as u64,
            }
        }
        Operation::Compare {
            ty,
            op,
            left,
            right,
        } => {
            let (a, b) = match ty {
                Type::Unit => (0, 0),
                Type::UInt(_) => (integer(values[&left]), integer(values[&right])),
                Type::Bool => (
                    u128::from(boolean(values[&left])),
                    u128::from(boolean(values[&right])),
                ),
            };
            Value::Bool(match op {
                Comparison::Equal => a == b,
                Comparison::NotEqual => a != b,
                Comparison::Less => a < b,
                Comparison::LessEqual => a <= b,
                Comparison::Greater => a > b,
                Comparison::GreaterEqual => a >= b,
            })
        }
    })
}

mod unit;
pub use unit::{Boundary, CompilationUnit, Export, FunctionId, UnitError};
