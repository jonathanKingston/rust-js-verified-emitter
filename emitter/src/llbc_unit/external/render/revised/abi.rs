//! Bind only the two checked DOM Result shapes, sharing one nominal error.
//! Never turn a Result into truthiness or recover from a host exception.
use super::{Renderer, Result};
use crate::llbc_unit::{
    LoweredLlbc,
    external::{U32, call, edge, host, instruction, params},
};
use c::{
    ResultArm::{Err as Failure, Ok as Success},
    Terminator, Type, ValueId,
};
use core_ir as c;

#[derive(Clone, Copy)]
pub(in crate::llbc_unit::external) struct Abi {
    pub(in crate::llbc_unit::external) done: c::FunctionId,
    pub(in crate::llbc_unit::external) effect: Type,
    pub(in crate::llbc_unit::external) word: Type,
    pub(in crate::llbc_unit::external) error: Type,
    pub(in crate::llbc_unit::external) child: c::FunctionId,
    pub(in crate::llbc_unit::external) scroll: c::HostCapabilityId,
    pub(in crate::llbc_unit::external) options: [u32; 4],
}

impl Abi {
    pub(super) fn bind(plan: &Renderer<'_>, unit: &mut LoweredLlbc<'_>) -> Result<Self> {
        let s = &plan.source;
        let element = *unit
            .records
            .ids
            .get(&s.header.element)
            .ok_or("missing renderer element layout")?;
        let opt = Type::OptionalRecord(element);
        let done = unit
            .calls
            .get(&plan.consumers.done)
            .ok_or("missing checked DOM result consumer")?;
        let [effect @ Type::Result(layout)] = done.parameters.as_slice() else {
            return Err("invalid DOM result consumer".into());
        };
        let error = layout.payload(Failure);
        let Type::Record(error_id) = error else {
            return Err("missing DOM error nominal".into());
        };
        if done.result != Type::Unit
            || layout.payload(Success) != Type::Unit
            || !unit.records.layouts.get(error_id.0).is_some_and(
                |r| matches!(&r.fields[..],[f] if f.name=="name" && f.ty==Type::String),
            )
        {
            return Err("expected original checked DOM unit result".into());
        }
        let error_payload = c::ResultPayload::Value(c::OptionPayload::Record(error_id));
        let mapped = c::ResultType::new(c::ResultPayload::OptionalRecord(element), error_payload);
        let word = Type::Result(c::ResultType::new(
            c::ResultPayload::Value(c::OptionPayload::UInt(c::UInt::U32)),
            error_payload,
        ));
        let function = |id, inputs: &[Type], output| {
            let call = unit
                .calls
                .get(&id)
                .ok_or("missing checked lookup dependency")?;
            if call.parameters != inputs || call.result != output {
                return Err("invalid renderer lookup dependency");
            }
            Ok(call.function)
        };
        let found = function(plan.consumers.found, &[Type::Result(mapped)], opt)?;
        let optional = function(s.header.required.optional_helper, &[U32], opt)?;
        let approved = |id, inputs: &[Type], output| {
            let cap = unit
                .records
                .host_signatures
                .get(&id)
                .ok_or("missing approved DOM method")?;
            if cap.parameters != inputs || cap.result != output {
                return Err("incorrect checked DOM signature");
            }
            Ok(cap.capability)
        };
        let query = approved(s.rows.update.child.query_host, &[U32, Type::Str], word)?;
        let (site, options) = s
            .rows
            .update
            .scroll
            .as_ref()
            .ok_or("missing original options")?;
        let scroll = approved(site.host, &[U32; 5], Type::Unit)?;
        let child = c::FunctionId(unit.functions.len());
        unit.functions
            .push(lookup(element, error, mapped, query, optional, found));
        Ok(Self {
            done: done.function,
            effect: *effect,
            word,
            error,
            child,
            scroll,
            options: *options,
        })
    }

    pub(in crate::llbc_unit::external) fn consume(self, adapter: &mut c::Function) -> Result<()> {
        let [block] = adapter.blocks.as_mut_slice() else {
            return Err("expected closed readonly adapter".into());
        };
        let Terminator::Return(value) = block.terminator else {
            return Err("missing original DOM result".into());
        };
        if adapter.result != self.effect {
            return Err("inconsistent DOM error type".into());
        }
        let id = block.parameters.len() + block.instructions.len();
        block.instructions.push(call(id, self.done, &[value.0]));
        block.terminator = Terminator::Return(ValueId(id));
        adapter.result = Type::Unit;
        Ok(())
    }
}

// The method converts a successful handle with the original optional helper.
// Both arms then pass through the very same ordinary consumer as root lookup.
fn lookup(
    element: c::RecordId,
    error: Type,
    layout: c::ResultType,
    query: c::HostCapabilityId,
    optional: c::FunctionId,
    found: c::FunctionId,
) -> c::Function {
    let item = Type::Record(element);
    let inputs = [item, Type::Str];
    let wrap = |id, arm, value| {
        instruction(
            id,
            c::Operation::Result {
                layout,
                arm,
                payload: ValueId(value),
            },
        )
    };
    c::Function {
        parameters: inputs.into(),
        result: item,
        blocks: vec![
            c::Block {
                parameters: params(0, &inputs),
                instructions: vec![
                    instruction(
                        2,
                        c::Operation::RecordField {
                            record: ValueId(0),
                            field: 0,
                        },
                    ),
                    host(3, query, &[2, 1]),
                ],
                terminator: Terminator::MatchResult {
                    result: ValueId(3),
                    ok: edge(1, &[]),
                    err: edge(2, &[]),
                },
            },
            c::Block {
                parameters: params(4, &[U32]),
                instructions: vec![call(5, optional, &[4]), wrap(6, Success, 5)],
                terminator: Terminator::Jump(edge(3, &[6])),
            },
            c::Block {
                parameters: params(7, &[error]),
                instructions: vec![wrap(8, Failure, 7)],
                terminator: Terminator::Jump(edge(3, &[8])),
            },
            c::Block {
                parameters: params(9, &[Type::Result(layout)]),
                instructions: vec![call(10, found, &[9])],
                terminator: Terminator::MatchOptionalRecord {
                    option: ValueId(10),
                    some: edge(4, &[]),
                    none: edge(5, &[]),
                },
            },
            c::Block {
                parameters: params(11, &[item]),
                instructions: vec![],
                terminator: Terminator::Return(ValueId(11)),
            },
            c::Block {
                parameters: vec![],
                instructions: vec![],
                terminator: Terminator::Trap(c::Trap::Explicit),
            },
        ],
    }
}
