//! Canonical elimination of a private Result into two option slots.
//! The caller must validate the complete unit, including these functions,
//! before executing it or passing it to a backend.
use crate::{
    self as c, Block, BlockId, Edge, FunctionId, Instruction, Operation as Op,
    ResultArm::{Err as Failure, Ok as Success},
    ResultType, Terminator, Type, ValueId as Id,
};

fn slot(ty: Type) -> Result<c::OptionPayload, String> {
    c::OptionPayload::of(ty).ok_or_else(|| "invalid Result payload".into())
}

/// The order agrees with both match edges in the packing function.
pub fn fields(layout: ResultType) -> Result<Vec<c::RecordField>, String> {
    [("ok", Success), ("err", Failure)]
        .into_iter()
        .map(|(name, arm)| {
            Ok(c::RecordField {
                name: name.into(),
                ty: Type::Option(slot(layout.payload(arm))?),
            })
        })
        .collect()
}

pub fn pack(layout: ResultType, id: c::RecordId) -> Result<c::Function, String> {
    let input = Type::Result(layout);
    let edge = |n| Edge {
        target: BlockId(n),
        arguments: vec![],
    };
    let entry = Block {
        parameters: vec![(Id(0), input)],
        instructions: vec![],
        terminator: Terminator::MatchResult {
            result: Id(0),
            ok: edge(1),
            err: edge(2),
        },
    };
    let branch = |start: usize, arm, other| -> Result<Block, String> {
        let payload = Id(start);
        let some = Id(start + 1);
        let none = Id(start + 2);
        let result = Id(start + 3);
        let fields = if arm == Success {
            vec![some, none]
        } else {
            vec![none, some]
        };
        Ok(Block {
            parameters: vec![(payload, layout.payload(arm))],
            instructions: vec![
                Instruction {
                    result: some,
                    operation: Op::OptionSome(payload),
                },
                Instruction {
                    result: none,
                    operation: Op::OptionNone(slot(layout.payload(other))?),
                },
                Instruction {
                    result,
                    operation: Op::Record { record: id, fields },
                },
            ],
            terminator: Terminator::Return(result),
        })
    };
    Ok(c::Function {
        parameters: vec![input],
        result: Type::Record(id),
        blocks: vec![
            entry,
            branch(1, Success, Failure)?,
            branch(5, Failure, Success)?,
        ],
    })
}

/// Evaluate the private function once before constructing either slot.
pub fn wrapper(
    parameters: Vec<Type>,
    root: FunctionId,
    packer: FunctionId,
    record: c::RecordId,
) -> c::Function {
    let result = Id(parameters.len());
    let packed = Id(result.0 + 1);
    let block = Block {
        parameters: parameters
            .iter()
            .enumerate()
            .map(|(i, t)| (Id(i), *t))
            .collect(),
        instructions: vec![
            Instruction {
                result,
                operation: Op::Call {
                    function: root,
                    arguments: (0..parameters.len()).map(Id).collect(),
                },
            },
            Instruction {
                result: packed,
                operation: Op::Call {
                    function: packer,
                    arguments: vec![result],
                },
            },
        ],
        terminator: Terminator::Return(packed),
    };
    c::Function {
        parameters,
        result: Type::Record(record),
        blocks: vec![block],
    }
}
