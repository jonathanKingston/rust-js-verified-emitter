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

// One private producer, one two-slot eliminator and one public wrapper.
// Both live receiver paths use exactly this call graph.
pub(crate) fn packed_unit(
    name: String,
    ir: c::Function,
    profile: c::PointerWidth,
    boundary: c::Boundary,
    capabilities: Vec<c::HostCapability>,
) -> Result<c::CompilationUnit, String> {
    let Type::Result(out) = ir.result else {
        return Err("expected private Result".into());
    };
    let id = c::RecordId(0);
    let layout = c::RecordLayout {
        fields: fields(out)?,
    };
    let packer = pack(out, id)?;
    let public = wrapper(ir.parameters.clone(), FunctionId(0), FunctionId(1), id);
    c::CompilationUnit::validate_with_hosts(
        vec![ir, packer, public],
        vec![c::Export {
            name,
            function: FunctionId(2),
        }],
        boundary,
        profile,
        vec![layout],
        vec![],
        capabilities,
    )
    .map_err(|e| e.to_string())
}

/// A borrowed scalar Option can only feed a closed scalar producer. The
/// backend additionally checks which instructions may observe its receiver.
#[derive(Debug)]
pub struct OptionEntry(c::CompilationUnit);

impl OptionEntry {
    pub fn new(name: String, ir: c::Function, profile: c::PointerWidth) -> Result<Self, String> {
        let word_or_bool = |ty| matches!(ty, Type::Bool | Type::UInt(c::UInt::U32));
        let ([Type::Option(payload), tail @ ..], Type::Result(out)) =
            (ir.parameters.as_slice(), ir.result)
        else {
            return Err("expected scalar Option to Result".into());
        };
        if !matches!(
            payload,
            c::OptionPayload::Bool | c::OptionPayload::UInt(c::UInt::U32)
        ) || !tail.iter().copied().all(word_or_bool)
            || ![Success, Failure]
                .iter()
                .all(|&arm| word_or_bool(out.payload(arm)))
        {
            return Err("unsupported Option to Result layout".into());
        }
        // Reject even a well-typed call into a synthetic packer or wrapper.
        // The source body must validate without any call or storage table.
        ir.clone().validate(profile).map_err(|e| e.to_string())?;
        packed_unit(name, ir, profile, c::Boundary::CheckedRustOptions, vec![]).map(Self)
    }
    pub fn core(&self) -> &c::CompilationUnit {
        &self.0
    }
}

/// Closed borrowed or owned text and condition with an owned success. A raw
/// Result cannot be an export, including under the text boundary.
#[derive(Debug)]
pub struct TextEntry(c::CompilationUnit);
impl TextEntry {
    pub fn new(name: String, ir: c::Function, profile: c::PointerWidth) -> Result<Self, String> {
        let Type::Result(layout) = ir.result else {
            return Err("expected text Result".into());
        };
        let inputs = &ir.parameters;
        if !matches!(inputs.len(), 2 | 3)
            || !(inputs.contains(&Type::Str)
                || (inputs.len() == 2 && inputs.contains(&Type::String)))
            || !inputs.contains(&Type::Bool)
            || (inputs.len() == 3 && !inputs.contains(&Type::UInt(c::UInt::U32)))
            || layout.payload(Success) != Type::String
            || layout.payload(Failure) != Type::UInt(c::UInt::U32)
        {
            return Err("unsupported text Result layout".into());
        }
        ir.clone().validate(profile).map_err(|e| e.to_string())?;
        packed_unit(name, ir, profile, c::Boundary::CheckedRustStrings, vec![]).map(Self)
    }
    pub fn core(&self) -> &c::CompilationUnit {
        &self.0
    }
}
