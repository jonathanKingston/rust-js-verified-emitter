//! Conservative local proof search only; not a validator or a preservation proof.
//! A hit reuses a completed true guard, never reloads a view's ordinary length.
use core_ir::{
    BlockId, Comparison, Edge, Operation, Terminator, Type, UInt, ValidatedFunction, Value, ValueId,
};

struct Incoming<'a> {
    block: usize,
    edge: &'a Edge,
    is_true: bool,
}
pub(crate) struct BoundsReuse<'a> {
    function: &'a ValidatedFunction,
    incoming: Vec<Vec<Incoming<'a>>>,
}
impl<'a> BoundsReuse<'a> {
    pub(crate) fn new(function: &'a ValidatedFunction) -> Self {
        let mut incoming: Vec<Vec<Incoming<'a>>> =
            (0..function.ir().blocks.len()).map(|_| vec![]).collect();
        for (block, source) in function.ir().blocks.iter().enumerate() {
            let mut add = |edge: &'a Edge, is_true| {
                incoming[edge.target.0].push(Incoming {
                    block,
                    edge,
                    is_true,
                })
            };
            match &source.terminator {
                Terminator::Jump(edge) => add(edge, false),
                Terminator::Branch { yes, no, .. } => {
                    add(yes, true);
                    add(no, false);
                }
                Terminator::MatchOptionalRecord { some, none, .. } => {
                    // Both paths enter the predecessor inventory. Neither
                    // carries an unsigned length comparison witness.
                    add(some, false);
                    add(none, false);
                }
                _ => {}
            }
        }
        Self { function, incoming }
    }
    // Only exact identity aliases. In both supported profiles U32 -> usize is
    // lossless and its native representation remains a Number, including -0.
    fn identity_cast(&self, block: usize, value: ValueId, target: UInt) -> bool {
        let source = self.function.value_type(BlockId(block), value);
        source == Some(Type::UInt(target))
            || (source == Some(Type::UInt(UInt::U32)) && target == UInt::Usize)
    }
    fn canonical(&self, block: usize, mut value: ValueId) -> ValueId {
        let instructions = &self.function.ir().blocks[block].instructions;
        // The validated block is SSA, with definitions before uses.
        for instruction in instructions.iter().rev() {
            if instruction.result == value {
                match instruction.operation {
                    Operation::Copy(source) => value = source,
                    Operation::Cast {
                        value: source,
                        target,
                    } if self.identity_cast(block, source, target) => value = source,
                    _ => break,
                }
            }
        }
        value
    }
    fn pure(&self, block: usize, operation: &Operation) -> bool {
        match operation {
            Operation::Copy(_)
            | Operation::Literal(Value::UInt { .. } | Value::Bool(_) | Value::Unit)
            | Operation::Compare { .. } => true,
            Operation::Cast { value, target } => self.identity_cast(block, *value, *target),
            // In particular, every other length read, get, call, record/storage
            // operation and checked arithmetic revokes this small search.
            _ => false,
        }
    }
    pub(crate) fn for_get(
        &self,
        mut block: usize,
        mut end: usize,
        mut slice: ValueId,
        mut index: ValueId,
    ) -> bool {
        let mut visited = vec![false; self.incoming.len()];
        loop {
            if visited[block] {
                return false;
            }
            visited[block] = true;
            let current = &self.function.ir().blocks[block];
            if !current.instructions[..end]
                .iter()
                .all(|i| self.pure(block, &i.operation))
            {
                return false;
            }
            slice = self.canonical(block, slice);
            index = self.canonical(block, index);
            // Entry also has an implicit caller edge; never infer a guard from
            // a backedge into entry. Count edges, not predecessor blocks.
            if block == 0 || self.incoming[block].len() != 1 {
                return false;
            }
            let incoming = &self.incoming[block][0];
            let previous = &self.function.ir().blocks[incoming.block];
            // A Some edge includes an implicit record argument. Keep both
            // match edges in the inventory, but never propagate facts over them.
            if visited[incoming.block]
                || matches!(previous.terminator, Terminator::MatchOptionalRecord { .. })
            {
                return false;
            }
            let substitute = |value| {
                current
                    .parameters
                    .iter()
                    .position(|(id, _)| *id == value)
                    .map(|n| incoming.edge.arguments[n])
            };
            let (Some(previous_slice), Some(previous_index)) =
                (substitute(slice), substitute(index))
            else {
                return false;
            };
            // Substitute both operands simultaneously, before canonicalizing in
            // the predecessor. Value IDs are local and may be reordered/reused.
            block = incoming.block;
            slice = self.canonical(block, previous_slice);
            index = self.canonical(block, previous_index);
            if incoming.is_true
                && let Terminator::Branch { condition, .. } = previous.terminator
            {
                let condition = self.canonical(block, condition);
                let compare = previous.instructions.iter().find(|i| i.result == condition);
                if let Some(Operation::Compare {
                    ty: Type::UInt(UInt::Usize),
                    op: Comparison::Less,
                    left,
                    right,
                }) = compare.map(|i| &i.operation)
                {
                    let left = self.canonical(block, *left);
                    let right = self.canonical(block, *right);
                    if left == index
                        && self.function.value_type(BlockId(block), index)
                            == Some(Type::UInt(UInt::U32))
                        && let Some(length) =
                            previous.instructions.iter().position(|i| i.result == right)
                        && let Operation::ByteSliceLength(view) =
                            previous.instructions[length].operation
                        && self.canonical(block, view) == slice
                        && previous.instructions[length + 1..]
                            .iter()
                            .all(|i| self.pure(block, &i.operation))
                    {
                        return true;
                    }
                }
            }
            end = previous.instructions.len();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn storage_operations_and_other_effects_are_never_transparent() {
        let function = core_ir::Function {
            parameters: vec![],
            result: Type::Unit,
            blocks: vec![core_ir::Block {
                parameters: vec![],
                instructions: vec![core_ir::Instruction {
                    result: ValueId(0),
                    operation: Operation::Literal(Value::Unit),
                }],
                terminator: Terminator::Return(ValueId(0)),
            }],
        }
        .validate(core_ir::PointerWidth::Bits64)
        .unwrap();
        let analysis = BoundsReuse::new(&function);
        for operation in [
            Operation::RecordRead {
                record: ValueId(0),
                field: 0,
            },
            Operation::RecordWrite {
                record: ValueId(0),
                field: 0,
                value: ValueId(0),
            },
            Operation::RecordSnapshot(ValueId(0)),
            Operation::Call {
                function: core_ir::FunctionId(0),
                arguments: vec![],
            },
            Operation::ByteSliceLength(ValueId(0)),
            Operation::ByteSliceGet {
                slice: ValueId(0),
                index: ValueId(0),
            },
        ] {
            assert!(!analysis.pure(0, &operation));
        }
    }
}
