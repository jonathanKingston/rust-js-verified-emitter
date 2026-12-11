//! Lower the checked live Change and Click schedules into private Core callees.
use super::{Effects, RO, RW, Result, U32, call, edge, host, instruction, params, text};
use crate::{
    llbc as l,
    scalar_core::{
        RecordContext,
        owned_text::projected_mut::change_click::{self as source, Authority},
        readonly_host_leaf::{self, Input, Output},
    },
};
use core_ir as c;
use serde_json::Value;
use std::collections::BTreeMap;

const BOOL: c::Type = c::Type::Bool;
const UNIT: c::Type = c::Type::Unit;
const MUTATE_PRIMARY: usize = 1;
const SECOND_SELECTOR: usize = 2;
const TARGET: usize = 3;
const SOME_TARGET: usize = 4;
const NO_TARGET: usize = 5;
const APPLY: usize = 6;
const MISS: usize = 7;

pub(super) struct Checked {
    authority: Authority,
    model: l::Id,
    schedule: Schedule,
}

enum Schedule {
    Change {
        schedule: source::Change,
        checked: CheckedGetter,
    },
    Click(source::Click),
}

struct CheckedGetter {
    element: l::Id,
    field: usize,
    host: l::Id,
    symbol: String,
}

impl Checked {
    pub(super) fn change_set_all(&self) -> Option<(&source::Change, l::Id, usize)> {
        match &self.schedule {
            Schedule::Change { schedule, checked } => {
                Some((schedule, checked.host, self.authority.model_field))
            }
            Schedule::Click(_) => None,
        }
    }

    pub(super) fn verify_change(
        input: &l::Source,
        records: &RecordContext<'_>,
        authority: Authority,
        checked: l::Id,
    ) -> Result<Self> {
        let schedule = source::check_change(input, records, authority, checked)?;
        let declaration = input
            .translated
            .fun_decls
            .get(schedule.checked.function)
            .and_then(Option::as_ref)
            .filter(|decl| decl.def_id == schedule.checked.function)
            .ok_or("Change missing the checked getter source")?;
        let getter = readonly_host_leaf::check(input, declaration, records)?;
        let [Input::ReceiverField(field)] = getter.arguments.as_slice() else {
            return Err("Change requires the checked getter's original handle field".into());
        };
        if getter.result != Output::ScalarBool {
            return Err("Change requires the original Boolean checked getter".into());
        }
        let symbol = input
            .translated
            .fun_decls
            .get(getter.host)
            .and_then(Option::as_ref)
            .filter(|decl| decl.def_id == getter.host)
            .and_then(|decl| decl.body["Extern"]["symbol"].as_str())
            .ok_or("Change requires the getter's authorized extern symbol")?;
        Ok(Self {
            authority,
            model: model(input, authority)?,
            schedule: Schedule::Change {
                schedule,
                checked: CheckedGetter {
                    element: getter.receiver,
                    field: *field,
                    host: getter.host,
                    symbol: symbol.to_owned(),
                },
            },
        })
    }

    pub(super) fn click(&self) -> Option<&source::Click> {
        match &self.schedule {
            Schedule::Click(click) => Some(click),
            Schedule::Change { .. } => None,
        }
    }

    pub(super) fn verify_click(
        input: &l::Source,
        records: &RecordContext<'_>,
        authority: Authority,
    ) -> Result<Self> {
        Ok(Self {
            authority,
            model: model(input, authority)?,
            schedule: Schedule::Click(source::check_click(input, records, authority)?),
        })
    }
}

fn model(input: &l::Source, authority: Authority) -> Result<l::Id> {
    input
        .translated
        .type_decls
        .get(authority.app)
        .and_then(Option::as_ref)
        .filter(|decl| decl.def_id == authority.app)
        .and_then(|decl| decl.kind["Struct"].get(authority.model_field))
        .and_then(|field| field.pointer("/ty/Untagged/Adt/id"))
        .and_then(Value::as_u64)
        .and_then(|id| l::Id::try_from(id).ok())
        .ok_or_else(|| "event arm requires its checked nominal Model field".into())
}

pub(super) fn lower(
    checked: &Checked,
    layouts: &BTreeMap<l::Id, c::RecordId>,
    ordinary: &BTreeMap<l::Id, c::HostCapabilityId>,
    callees: &BTreeMap<l::Id, c::FunctionId>,
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    let nominal = |id| {
        layouts
            .get(&id)
            .copied()
            .ok_or("event arm missing its checked nominal record layout")
    };
    let private = |id| {
        callees
            .get(&id)
            .copied()
            .ok_or("event arm missing its checked private callee")
    };
    let app_record = nominal(checked.authority.app)?;
    let model_record = nominal(checked.model)?;
    let app = external(app_record, RW);
    let model = external(model_record, RW);
    let event = c::Type::Record(nominal(checked.authority.event)?);
    let visible = [app, event];
    let by_id = match &checked.schedule {
        Schedule::Change { schedule, .. } => &schedule.one,
        Schedule::Click(schedule) => &schedule.destroy,
    };
    let matches = private(by_id.selected.call.function)?;
    let target_id = private(by_id.target.function)?;
    let mutate = private(by_id.on_some.mutation.function)?;
    let apply = private(by_id.on_some.apply.function)?;

    // Resolve all original bindings before extending the unit's external
    // effects. A refusal leaves capability enrollment untouched.
    let primary = match &checked.schedule {
        Schedule::Change { schedule, checked } => {
            if schedule.all.apply.function != by_id.on_some.apply.function {
                return Err("Change requires the same checked Apply at both sites".into());
            }
            Primary::ToggleAll {
                closest: private(schedule.closest.call.function)?,
                selector: &schedule.closest.selector,
                element: c::Type::Record(nominal(checked.element)?),
                handle_field: checked.field,
                getter: checked_host(checked, ordinary, effects)?,
                mutate: private(schedule.all.mutation.function)?,
            }
        }
        Schedule::Click(schedule) => {
            if schedule.clear.apply.function != by_id.on_some.apply.function {
                return Err("Click requires the same checked Apply at both sites".into());
            }
            Primary::Clear {
                matches: private(schedule.matches.call.function)?,
                selector: &schedule.matches.selector,
                mutate: private(schedule.clear.mutation.function)?,
            }
        }
    };
    let capture = effects.add(
        "capture_event_model",
        c::ExternalEffect::CaptureRecord {
            record: app_record,
            field: checked.authority.model_field,
            parent_access: RW,
            access: RW,
        },
        &[app],
        model,
    );
    let share = effects.add(
        "share_event_app",
        c::ExternalEffect::ShareRecord { record: app_record },
        &[app],
        external(app_record, RO),
    );
    let [entry, primary] = primary.blocks(visible, capture);
    let blocks = vec![
        entry,
        primary,
        c::Block {
            parameters: params(9, &visible),
            instructions: vec![
                text(11, &by_id.selected.selector),
                call(12, matches, &[10, 11]),
            ],
            terminator: c::Terminator::Branch {
                condition: c::ValueId(12),
                yes: edge(TARGET, &[9, 10]),
                no: edge(MISS, &[]),
            },
        },
        c::Block {
            parameters: params(13, &visible),
            instructions: vec![call(15, target_id, &[14])],
            terminator: c::Terminator::MatchOptionalRecord {
                option: c::ValueId(15),
                some: edge(SOME_TARGET, &[13]),
                none: edge(NO_TARGET, &[13]),
            },
        },
        c::Block {
            parameters: params(16, &[U32, app]),
            instructions: vec![host(18, capture, &[17]), call(19, mutate, &[18, 16])],
            terminator: c::Terminator::Jump(edge(APPLY, &[17, 19])),
        },
        c::Block {
            parameters: params(20, &[app]),
            instructions: vec![instruction(
                21,
                c::Operation::Literal(c::Value::Bool(false)),
            )],
            terminator: c::Terminator::Jump(edge(APPLY, &[20, 21])),
        },
        c::Block {
            parameters: params(22, &[app, BOOL]),
            instructions: vec![host(24, share, &[22]), call(25, apply, &[24, 23])],
            terminator: c::Terminator::Return(c::ValueId(25)),
        },
        c::Block {
            parameters: vec![],
            instructions: vec![instruction(26, c::Operation::Literal(c::Value::Unit))],
            terminator: c::Terminator::Return(c::ValueId(26)),
        },
    ];
    Ok(c::Function {
        parameters: visible.to_vec(),
        result: UNIT,
        blocks,
    })
}

fn external(record: c::RecordId, access: c::RecordAccess) -> c::Type {
    c::Type::External(c::ExternalType::Record { record, access })
}

fn checked_host(
    getter: &CheckedGetter,
    ordinary: &BTreeMap<l::Id, c::HostCapabilityId>,
    effects: &Effects<'_>,
) -> Result<c::HostCapabilityId> {
    let id = *ordinary
        .get(&getter.host)
        .ok_or("Change missing the authorized checked getter")?;
    if effects.capabilities.get(id.0).is_none_or(|decl| {
        decl.name != getter.symbol || decl.parameters != [U32] || decl.result != BOOL
    }) || effects
        .abi
        .capabilities
        .iter()
        .any(|effect| effect.id == id)
    {
        return Err("Change checked getter identity or signature mismatch".into());
    }
    Ok(id)
}

enum Primary<'a> {
    ToggleAll {
        closest: c::FunctionId,
        selector: &'a str,
        element: c::Type,
        handle_field: usize,
        getter: c::HostCapabilityId,
        mutate: c::FunctionId,
    },
    Clear {
        matches: c::FunctionId,
        selector: &'a str,
        mutate: c::FunctionId,
    },
}

impl Primary<'_> {
    fn blocks(self, visible: [c::Type; 2], capture: c::HostCapabilityId) -> [c::Block; 2] {
        let [app, _] = visible;
        match self {
            Self::ToggleAll {
                closest,
                selector,
                element,
                handle_field,
                getter,
                mutate,
            } => [
                c::Block {
                    parameters: params(0, &visible),
                    instructions: vec![text(2, selector), call(3, closest, &[1, 2])],
                    terminator: c::Terminator::MatchOptionalRecord {
                        option: c::ValueId(3),
                        some: edge(MUTATE_PRIMARY, &[0]),
                        none: edge(SECOND_SELECTOR, &[0, 1]),
                    },
                },
                c::Block {
                    parameters: params(4, &[element, app]),
                    instructions: vec![
                        // A getter can change app.model. The captured Model
                        // remains the mutation target even if it does.
                        host(6, capture, &[5]),
                        instruction(
                            7,
                            c::Operation::RecordField {
                                record: c::ValueId(4),
                                field: handle_field,
                            },
                        ),
                        host(8, getter, &[7]),
                        call(27, mutate, &[6, 8]),
                    ],
                    terminator: c::Terminator::Jump(edge(APPLY, &[5, 27])),
                },
            ],
            Self::Clear {
                matches,
                selector,
                mutate,
            } => [
                c::Block {
                    parameters: params(0, &visible),
                    instructions: vec![text(2, selector), call(3, matches, &[1, 2])],
                    terminator: c::Terminator::Branch {
                        condition: c::ValueId(3),
                        yes: edge(MUTATE_PRIMARY, &[0]),
                        no: edge(SECOND_SELECTOR, &[0, 1]),
                    },
                },
                c::Block {
                    parameters: params(4, &[app]),
                    instructions: vec![host(5, capture, &[4]), call(6, mutate, &[5])],
                    terminator: c::Terminator::Jump(edge(APPLY, &[4, 6])),
                },
            ],
        }
    }
}

#[cfg(test)]
mod tests;
