//! Keep source constructors and matches in Core's checked Result type.
//! Export/nesting is an explicit typed elimination into two Option slots,
//! never relaxation of ResultExport or ResultField.
use super::*;
use c::{
    Block, BlockId, Edge, FunctionId, Instruction,
    ResultArm::{Err as Failure, Ok as Success},
    ResultType, Terminator,
};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Work {
    Source(usize),
    Pack(ResultType, c::RecordId),
}

fn slot(ty: Type) -> Result<c::OptionPayload> {
    c::OptionPayload::of(ty).ok_or_else(|| "invalid Result payload".into())
}
impl Context<'_> {
    pub(super) fn packed(&mut self, layout: ResultType) -> Result<(FunctionId, c::RecordId)> {
        if let Some((i, Work::Pack(_, id))) = self
            .queue
            .iter()
            .enumerate()
            .find(|(_, w)| matches!(w,Work::Pack(t,_) if *t==layout))
        {
            return Ok((FunctionId(i), *id));
        }
        let fields = [("ok", Success), ("err", Failure)]
            .into_iter()
            .map(|(name, arm)| {
                Ok(c::RecordField {
                    name: name.into(),
                    ty: Type::Option(slot(layout.payload(arm))?),
                })
            })
            .collect::<Result<_>>()?;
        let record = self.record(fields)?;
        self.sums.insert(record, Sum::Result);
        let function = FunctionId(self.queue.len());
        self.queue.push(Work::Pack(layout, record));
        Ok((function, record))
    }

    pub(super) fn result_type(&mut self, a: &l::Adt, depth: usize) -> Result<ResultType> {
        let decl = self.result.ok_or("missing standard Result")?;
        let [ok, err] = l::result_schema::payloads(decl, a)?.ok_or("invalid standard Result")?;
        let mut side = |index: usize, t: &l::Type| -> Result<c::ResultPayload> {
            let mut ty = self.value(t, depth + 1)?;
            if ty == Type::Unit
                && !scalar_core::vectors::external_remove::canonical_unit(
                    self.source,
                    &a.generics["types"][index],
                )
            {
                return Err("expected canonical unit Result payload".into());
            }
            if let Type::Result(layout) = ty {
                ty = Type::Record(self.packed(layout)?.1);
            }
            Ok(c::ResultPayload::Value(slot(ty)?))
        };
        Ok(ResultType::new(side(0, ok.get())?, side(1, err.get())?))
    }
}

pub(super) fn pack(layout: ResultType, id: c::RecordId) -> Result<c::Function> {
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
    let branch = |start: usize, arm, other| -> Result<Block> {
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

pub(super) fn export(
    functions: &mut Vec<c::Function>,
    context: &mut Context,
    root: usize,
) -> Result<FunctionId> {
    let f = &functions[root];
    let Type::Result(layout) = f.result else {
        return Ok(FunctionId(root));
    };
    let parameters = f.parameters.clone();
    let (packer, record) = context.packed(layout)?;
    if packer.0 >= functions.len() {
        return Err("missing public Result packer".into());
    }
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
                    function: FunctionId(root),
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
    let export = FunctionId(functions.len());
    functions.push(c::Function {
        parameters,
        result: Type::Record(record),
        blocks: vec![block],
    });
    Ok(export)
}
