//! Core lowering for a checked live save followed by a fresh render observation.
use super::{Effects, RO, call, edge, host};
use core_ir as c;

pub(crate) struct ApplyLayout {
    pub(crate) app: c::RecordId,
    pub(crate) model: c::RecordId,
    pub(crate) model_field: usize,
    pub(crate) editing_field: usize,
}

impl ApplyLayout {
    pub(crate) fn app_type(&self) -> c::Type {
        c::Type::External(c::ExternalType::Record {
            record: self.app,
            access: RO,
        })
    }

    pub(crate) fn model_type(&self) -> c::Type {
        c::Type::External(c::ExternalType::Record {
            record: self.model,
            access: RO,
        })
    }

    pub(crate) fn editing_type(&self) -> c::Type {
        c::Type::External(c::ExternalType::OptionalU32Observation {
            record: self.app,
            field: self.editing_field,
        })
    }
}

pub(crate) fn lower_live_apply(
    layout: &ApplyLayout,
    save: c::FunctionId,
    render: c::FunctionId,
    effects: &mut Effects<'_>,
) -> c::Function {
    let app = layout.app_type();
    let model = layout.model_type();
    let option = layout.editing_type();
    let capture_model = effects.add(
        "capture_consumer_model",
        c::ExternalEffect::CaptureRecord {
            record: layout.app,
            field: layout.model_field,
            parent_access: RO,
            access: RO,
        },
        &[app],
        model,
    );
    let capture_option = effects.add(
        "capture_consumer_optional",
        c::ExternalEffect::ReadOptionalU32Field {
            record: layout.app,
            field: layout.editing_field,
            access: RO,
        },
        &[app],
        option,
    );
    c::Function {
        parameters: vec![app, c::Type::Bool],
        result: c::Type::Unit,
        blocks: vec![
            c::Block {
                parameters: vec![(c::ValueId(0), app), (c::ValueId(1), c::Type::Bool)],
                instructions: vec![],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(1),
                    yes: edge(1, &[0]),
                    no: edge(2, &[0]),
                },
            },
            c::Block {
                parameters: vec![(c::ValueId(2), app)],
                instructions: vec![host(3, capture_model, &[2]), call(4, save, &[3])],
                terminator: c::Terminator::Jump(edge(2, &[2])),
            },
            c::Block {
                parameters: vec![(c::ValueId(5), app)],
                instructions: vec![
                    host(6, capture_model, &[5]),
                    host(7, capture_option, &[5]),
                    call(8, render, &[6, 7]),
                ],
                terminator: c::Terminator::Return(c::ValueId(8)),
            },
        ],
    }
}
