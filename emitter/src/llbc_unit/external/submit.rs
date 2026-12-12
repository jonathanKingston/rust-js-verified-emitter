//! The closed Submit arm. Root admission and the three local callees are
//! separate. The directly called DOM bindings have their ordinary signatures.
use super::{Effects, RO, RW, Result, U32, edge, host, instruction};
use crate::{
    llbc as l,
    scalar_core::{
        RecordContext,
        owned_text::projected_mut::submit::{self, Authority, Witness},
    },
};
use core_ir as c;
use serde_json::Value;
use std::collections::BTreeMap;

const TEXT: c::Type = c::Type::Str;
const OWNED_TEXT: c::Type = c::Type::String;
#[cfg(test)]
const BOOL: c::Type = c::Type::Bool;
const UNIT: c::Type = c::Type::Unit;

pub(super) struct Checked {
    pub(super) source: Witness,
    selector: String,
    app: l::Id,
    model: l::Id,
    event: l::Id,
    element: l::Id,
    prevent: HostSource,
    value: HostSource,
    clear: HostSource,
}

struct HostSource {
    declaration: l::Id,
    symbol: String,
}

impl Checked {
    pub(super) fn selector(&self) -> &str {
        &self.selector
    }

    pub(super) fn verify(
        source: &l::Source,
        records: &RecordContext<'_>,
        authority: Authority<'_>,
    ) -> Result<Self> {
        let selector = authority.selector.to_owned();
        let app = authority.app;
        let event = authority.event;
        let element = nominal(&authority.required.signature["output"])?;
        let model = source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|decl| decl.def_id == app)
            .and_then(|decl| decl.kind["Struct"].get(authority.model_field))
            .ok_or_else(|| "Submit requires its original nominal Model field".to_owned())
            .and_then(|field| nominal(&field["ty"]))?;
        let witness = submit::check(source, records, authority)?;
        let resolve = |call: &submit::Call| {
            let declaration = call
                .host
                .ok_or("Submit requires an approved ordinary host")?;
            let symbol = source
                .translated
                .fun_decls
                .iter()
                .flatten()
                .find(|decl| decl.def_id == declaration)
                .and_then(|decl| decl.body["Extern"]["symbol"].as_str())
                .ok_or("Submit requires the original extern symbol")?;
            Ok::<_, String>(HostSource {
                declaration,
                symbol: symbol.to_owned(),
            })
        };
        let prevent = resolve(&witness.prevent)?;
        let value = resolve(&witness.value)?;
        let clear = resolve(&witness.clear)?;
        Ok(Self {
            source: witness,
            selector,
            app,
            model,
            event,
            element,
            prevent,
            value,
            clear,
        })
    }
}

fn nominal(ty: &Value) -> Result<l::Id> {
    ty.pointer("/Untagged/Adt/id")
        .and_then(Value::as_u64)
        .and_then(|id| l::Id::try_from(id).ok())
        .ok_or_else(|| "Submit requires an original nominal record".into())
}

fn checked_host(
    source: &HostSource,
    parameters: &[c::Type],
    result: c::Type,
    ordinary: &BTreeMap<l::Id, c::HostCapabilityId>,
    effects: &Effects<'_>,
) -> Result<c::HostCapabilityId> {
    let id = *ordinary
        .get(&source.declaration)
        .ok_or("Submit missing a checked host binding")?;
    if !effects.capabilities.get(id.0).is_some_and(|binding| {
        binding.name == source.symbol
            && binding.parameters == parameters
            && binding.result == result
    }) || effects
        .abi
        .capabilities
        .iter()
        .any(|effect| effect.id == id)
    {
        return Err("Submit checked host binding signature or identity mismatch".into());
    }
    Ok(id)
}

pub(super) fn lower(
    checked: &Checked,
    records: &BTreeMap<l::Id, c::RecordId>,
    ordinary: &BTreeMap<l::Id, c::HostCapabilityId>,
    callees: &BTreeMap<l::Id, c::FunctionId>,
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    let nominal = |id: l::Id| {
        records
            .get(&id)
            .copied()
            .ok_or("Submit missing a checked record layout")
    };
    let private = |id: l::Id| {
        callees
            .get(&id)
            .copied()
            .ok_or("Submit missing a checked private callee")
    };
    let app_id = nominal(checked.app)?;
    let model_id = nominal(checked.model)?;
    let event = c::Type::Record(nominal(checked.event)?);
    let element = c::Type::Record(nominal(checked.element)?);
    let required = private(checked.source.required.function)?;
    let model_append = private(checked.source.append_callee)?;
    let apply = private(checked.source.apply.function)?;
    let prevent = checked_host(&checked.prevent, &[U32], UNIT, ordinary, effects)?;
    let value = checked_host(&checked.value, &[U32], OWNED_TEXT, ordinary, effects)?;
    let clear = checked_host(&checked.clear, &[U32, TEXT], UNIT, ordinary, effects)?;

    let app = c::Type::External(c::ExternalType::Record {
        record: app_id,
        access: RW,
    });
    let shared_app = c::Type::External(c::ExternalType::Record {
        record: app_id,
        access: RO,
    });
    let model = c::Type::External(c::ExternalType::Record {
        record: model_id,
        access: RW,
    });
    let capture = effects.add(
        "capture_submit_model",
        c::ExternalEffect::CaptureRecord {
            record: app_id,
            field: checked.source.reservation.field,
            parent_access: RW,
            access: RW,
        },
        &[app],
        model,
    );
    let share = effects.add(
        "share_submit_app",
        c::ExternalEffect::ShareRecord { record: app_id },
        &[app],
        shared_app,
    );
    let v = c::ValueId;
    let handle_field = |record| c::Operation::RecordField {
        record: v(record),
        field: 0,
    };
    let call = |index, function, arguments: &[usize]| {
        instruction(
            index,
            c::Operation::Call {
                function,
                arguments: arguments.iter().copied().map(v).collect(),
            },
        )
    };
    // The value getter may replace App.model. Capture only after it returns,
    // and before borrowing the title and entering the private Model append.
    Ok(c::Function {
        parameters: vec![app, event],
        result: UNIT,
        blocks: vec![
            c::Block {
                parameters: vec![(v(0), app), (v(1), event)],
                instructions: vec![
                    instruction(2, handle_field(1)),
                    host(3, prevent, &[2]),
                    instruction(
                        4,
                        c::Operation::Literal(c::Value::Str(checked.selector.as_str().into())),
                    ),
                    call(5, required, &[4]),
                    instruction(6, handle_field(5)),
                    host(7, value, &[6]),
                    host(8, capture, &[0]),
                    instruction(9, c::Operation::StringAsStr(v(7))),
                    call(10, model_append, &[8, 9]),
                ],
                terminator: c::Terminator::Branch {
                    condition: v(10),
                    yes: edge(1, &[0, 5]),
                    no: edge(2, &[]),
                },
            },
            c::Block {
                parameters: vec![(v(11), app), (v(12), element)],
                instructions: vec![
                    instruction(13, handle_field(12)),
                    instruction(14, c::Operation::Literal(c::Value::Str("".into()))),
                    host(15, clear, &[13, 14]),
                    host(16, share, &[11]),
                    instruction(17, c::Operation::Literal(c::Value::Bool(true))),
                    call(18, apply, &[16, 17]),
                ],
                terminator: c::Terminator::Return(v(18)),
            },
            c::Block {
                parameters: vec![],
                instructions: vec![instruction(19, c::Operation::Literal(c::Value::Unit))],
                terminator: c::Terminator::Return(v(19)),
            },
        ],
    })
}

#[cfg(test)]
pub(super) mod tests;
