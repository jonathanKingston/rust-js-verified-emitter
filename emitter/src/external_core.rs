//! Shared Core lowering for checked external effects.
use core_ir as c;

mod apply;
mod bool_map;
mod dispatch;
pub(crate) mod indexed_removal;
pub(crate) mod model_edit;
pub(crate) mod snapshot;
pub(crate) use apply::{ApplyLayout, lower_live_apply};
pub(crate) use bool_map::{BoolMapLayout, lower_conditional_bool_map};
pub(crate) use dispatch::lower_dispatch;

pub(crate) const RW: c::RecordAccess = c::RecordAccess::ReadWrite;
pub(crate) const RO: c::RecordAccess = c::RecordAccess::ReadOnly;

pub(crate) const U32: c::Type = c::Type::UInt(c::UInt::U32);

pub(crate) fn word(id: usize, value: u32) -> c::Instruction {
    instruction(
        id,
        c::Operation::Literal(c::Value::UInt {
            ty: c::UInt::U32,
            value: value.into(),
        }),
    )
}

pub(crate) struct Effects<'a> {
    pub(crate) function: c::FunctionId,
    pub(crate) capabilities: &'a mut Vec<c::HostCapability>,
    pub(crate) abi: &'a mut c::ExternalAbi,
}

impl Effects<'_> {
    pub(crate) fn add(
        &mut self,
        name: &str,
        effect: c::ExternalEffect,
        parameters: &[c::Type],
        result: c::Type,
    ) -> c::HostCapabilityId {
        let id = c::HostCapabilityId(self.capabilities.len());
        self.capabilities.push(c::HostCapability {
            name: format!("@external/{}/{name}", self.function.0),
            parameters: parameters.to_vec(),
            result,
        });
        self.abi
            .capabilities
            .push(c::ExternalCapability { id, effect });
        id
    }
}

pub(crate) fn instruction(id: usize, operation: c::Operation) -> c::Instruction {
    c::Instruction {
        result: c::ValueId(id),
        operation,
    }
}

pub(crate) fn host(
    id: usize,
    capability: c::HostCapabilityId,
    arguments: &[usize],
) -> c::Instruction {
    instruction(
        id,
        c::Operation::HostCall {
            capability,
            arguments: arguments.iter().copied().map(c::ValueId).collect(),
        },
    )
}

pub(crate) fn edge(target: usize, arguments: &[usize]) -> c::Edge {
    c::Edge {
        target: c::BlockId(target),
        arguments: arguments.iter().copied().map(c::ValueId).collect(),
    }
}

pub(crate) fn call(id: usize, function: c::FunctionId, arguments: &[usize]) -> c::Instruction {
    instruction(
        id,
        c::Operation::Call {
            function,
            arguments: arguments.iter().copied().map(c::ValueId).collect(),
        },
    )
}

pub(crate) struct DrainLayout {
    pub(crate) root: c::RecordId,
    pub(crate) vector_field: usize,
    pub(crate) element: c::RecordId,
    pub(crate) host_field: usize,
}

pub(crate) fn drain_root_type(record: c::RecordId) -> c::Type {
    c::Type::External(c::ExternalType::Record { record, access: RW })
}

/// The caller authenticates the source schedule and the ordinary checked host.
/// The ordered Core effects reobserve the caller's live vector on each
/// iteration and return Unit without replacing any caller record or vector.
pub(crate) fn lower_drain_root(
    layout: DrainLayout,
    checked_host: c::HostCapabilityId,
    id: c::FunctionId,
    caps: &mut Vec<c::HostCapability>,
    abi: &mut c::ExternalAbi,
) -> c::Function {
    let DrainLayout {
        root: record,
        vector_field,
        element,
        host_field,
    } = layout;
    let input = drain_root_type(record);
    let row = c::Type::External(c::ExternalType::Record {
        record: element,
        access: RO,
    });
    let vector = |access| c::Type::External(c::ExternalType::Vector { element, access });
    let capture = |access| c::ExternalEffect::CaptureVector {
        record,
        field: vector_field,
        access,
    };
    abi.roots.push(id);
    let mut effects = Effects {
        function: id,
        capabilities: caps,
        abi,
    };
    // The nonempty guard and the writable capture are separate observations.
    // Mutate the second capture before reading the removed row for the host.
    let capture_read = effects.add("read", capture(RO), &[input], vector(RO));
    let positive = effects.add(
        "nonempty",
        c::ExternalEffect::LengthPositive { element },
        &[vector(RO)],
        c::Type::Bool,
    );
    let capture_write = effects.add("write", capture(RW), &[input], vector(RW));
    let remove = effects.add(
        "remove_first",
        c::ExternalEffect::RemoveFirst { element },
        &[vector(RW)],
        row,
    );
    let invoke = effects.add(
        "invoke",
        c::ExternalEffect::CallU32Field {
            record: element,
            field: host_field,
            checked_host,
        },
        &[row],
        c::Type::Unit,
    );
    let observe = |result, capability, argument| c::Instruction {
        result: c::ValueId(result),
        operation: c::Operation::HostCall {
            capability,
            arguments: vec![c::ValueId(argument)],
        },
    };
    c::Function {
        parameters: vec![input],
        result: c::Type::Unit,
        blocks: vec![
            c::Block {
                parameters: vec![(c::ValueId(0), input)],
                instructions: vec![observe(1, capture_read, 0), observe(2, positive, 1)],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(2),
                    yes: c::Edge {
                        target: c::BlockId(1),
                        arguments: vec![c::ValueId(0)],
                    },
                    no: c::Edge {
                        target: c::BlockId(2),
                        arguments: vec![],
                    },
                },
            },
            c::Block {
                parameters: vec![(c::ValueId(3), input)],
                instructions: vec![
                    observe(4, capture_write, 3),
                    observe(5, remove, 4),
                    observe(6, invoke, 5),
                ],
                terminator: c::Terminator::Jump(c::Edge {
                    target: c::BlockId(0),
                    arguments: vec![c::ValueId(3)],
                }),
            },
            c::Block {
                parameters: vec![],
                instructions: vec![c::Instruction {
                    result: c::ValueId(7),
                    operation: c::Operation::Literal(c::Value::Unit),
                }],
                terminator: c::Terminator::Return(c::ValueId(7)),
            },
        ],
    }
}
