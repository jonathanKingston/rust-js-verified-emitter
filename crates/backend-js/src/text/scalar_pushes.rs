//! Recover ordered copies from a closed, public fresh vector producer.
//! No reads, conditional exits, input receivers or extra effects. The
//! caller also excludes private call targets and hosted units.
use super::Fresh;
use core_ir::{Function, Operation, Terminator, Type, UInt, Value, VectorElement};
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
enum Origin {
    Argument(usize),
    Receiver(usize),
    Unit,
}

pub(super) fn plan(ir: &Function) -> Option<Fresh> {
    let Type::Vector(
        element @ (VectorElement::Bool
        | VectorElement::UInt(UInt::U32)
        | VectorElement::I32
        | VectorElement::F64),
    ) = ir.result
    else {
        return None;
    };
    if ir.parameters.is_empty() || ir.parameters.iter().any(|ty| *ty != element.ty()) {
        return None;
    }
    // Copying an older receiver is harmless only while it stays unused.
    // An append or return consuming it would expose a different value.
    let mut args = (0..ir.parameters.len())
        .map(Origin::Argument)
        .collect::<Vec<_>>();
    let mut created = false;
    let mut appends = vec![];
    for (index, block) in ir.blocks.iter().enumerate() {
        if block.parameters.len() != args.len() {
            return None;
        }
        let mut env = block
            .parameters
            .iter()
            .map(|(id, _)| *id)
            .zip(args)
            .collect::<BTreeMap<_, _>>();
        for instruction in &block.instructions {
            let value = match instruction.operation {
                Operation::VectorEmpty(e) if e == element && !created => {
                    created = true;
                    Origin::Receiver(0)
                }
                Operation::Copy(id) => *env.get(&id)?,
                Operation::Literal(Value::Unit) => Origin::Unit,
                Operation::VectorAppend { vector, value }
                | Operation::VectorAppendWithCapacityTrap { vector, value } => {
                    let Origin::Receiver(version) = *env.get(&vector)? else {
                        return None;
                    };
                    let Origin::Argument(formal) = *env.get(&value)? else {
                        return None;
                    };
                    if version != appends.len() || version >= u32::MAX as usize {
                        return None;
                    }
                    appends.push(formal);
                    Origin::Receiver(appends.len())
                }
                _ => return None,
            };
            env.insert(instruction.result, value);
        }
        match &block.terminator {
            Terminator::Jump(edge) if edge.target.0 == index + 1 => {
                // Each right hand side is resolved in the previous frame.
                args = edge
                    .arguments
                    .iter()
                    .map(|id| env.get(id).copied())
                    .collect::<Option<_>>()?;
            }
            Terminator::Return(id) if index + 1 == ir.blocks.len() && !appends.is_empty() => {
                let Origin::Receiver(version) = *env.get(id)? else {
                    return None;
                };
                return (version == appends.len()).then_some(Fresh {
                    arity: ir.parameters.len(),
                    formal_name: "value",
                    appends,
                });
            }
            _ => return None,
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_ir::{Block, BlockId, Edge, Instruction, ValueId};

    fn sequence() -> Function {
        let v = ValueId;
        let op = |id, operation| Instruction {
            result: v(id),
            operation,
        };
        let vector = Type::Vector(VectorElement::Bool);
        Function {
            parameters: vec![Type::Bool; 2],
            result: vector,
            blocks: vec![
                Block {
                    parameters: vec![(v(0), Type::Bool), (v(1), Type::Bool)],
                    instructions: vec![
                        op(2, Operation::VectorEmpty(VectorElement::Bool)),
                        op(3, Operation::Copy(v(1))),
                        op(
                            4,
                            Operation::VectorAppendWithCapacityTrap {
                                vector: v(2),
                                value: v(3),
                            },
                        ),
                        op(5, Operation::Literal(Value::Unit)),
                    ],
                    terminator: Terminator::Jump(Edge {
                        target: BlockId(1),
                        arguments: vec![v(1), v(0), v(2), v(4)],
                    }),
                },
                Block {
                    parameters: vec![
                        (v(6), Type::Bool),
                        (v(7), Type::Bool),
                        (v(8), vector),
                        (v(9), vector),
                    ],
                    instructions: vec![op(
                        10,
                        Operation::VectorAppend {
                            vector: v(9),
                            value: v(7),
                        },
                    )],
                    terminator: Terminator::Return(v(10)),
                },
            ],
        }
    }

    #[test]
    fn uses_predecessor_and_simultaneous_edges_only() {
        assert_eq!(plan(&sequence()).unwrap().appends, [1, 0]);
        let mut ir = sequence();
        ir.blocks[1].instructions[0].operation = Operation::VectorAppend {
            vector: ValueId(8),
            value: ValueId(7),
        };
        assert!(plan(&ir).is_none());
        let mut ir = sequence();
        ir.blocks[1].terminator = Terminator::Return(ValueId(9));
        assert!(plan(&ir).is_none());
        let mut ir = sequence();
        ir.blocks[0].instructions[1].operation = Operation::Literal(Value::Bool(true));
        assert!(plan(&ir).is_none());
        let mut ir = sequence();
        ir.blocks[0].terminator = Terminator::Jump(Edge {
            target: BlockId(0),
            arguments: vec![ValueId(1), ValueId(0)],
        });
        assert!(plan(&ir).is_none());
    }
}
