//! Lower the original checked edit handlers as private Core functions.
use super::{Effects, RO, RW, Result, U32, call, edge, host, instruction, params, text};
use crate::{
    llbc as l,
    scalar_core::{
        RecordContext,
        owned_text::projected_mut::edits::{begin, finish, keyboard},
    },
};
use core_ir as c;
use serde_json::Value;
use std::collections::BTreeMap;

const BOOL: c::Type = c::Type::Bool;
const UNIT: c::Type = c::Type::Unit;
const STR: c::Type = c::Type::Str;
const OWNED: c::Type = c::Type::String;
const OPTION: c::Type = c::Type::Option(c::OptionPayload::UInt(c::UInt::U32));
const V: fn(usize) -> c::ValueId = c::ValueId;

struct Parent {
    app: l::Id,
    event: l::Id,
}

pub(super) struct CheckedBegin {
    parent: Parent,
    source: begin::Witness,
}

impl CheckedBegin {
    pub(super) fn source(&self) -> &begin::Witness {
        &self.source
    }

    pub(super) fn verify(
        input: &l::Source,
        records: &RecordContext<'_>,
        authority: begin::Authority<'_>,
    ) -> Result<Self> {
        let parent = Parent {
            app: authority.app,
            event: authority.event,
        };
        Ok(Self {
            parent,
            source: begin::check(input, records, authority)?,
        })
    }
}

pub(super) struct CheckedFinish {
    parent: Parent,
    model: l::Id,
    element: l::Id,
    closest: l::Id,
    value: Host,
    source: finish::Witness,
}

impl CheckedFinish {
    pub(super) fn source(&self) -> &finish::Witness {
        &self.source
    }

    pub(super) fn verify(
        input: &l::Source,
        records: &RecordContext<'_>,
        authority: finish::Authority<'_>,
    ) -> Result<Self> {
        let parent = Parent {
            app: authority.app,
            event: authority.event,
        };
        let element = authority.element;
        let closest = authority.closest.def_id;
        let field = authority.model_field;
        let source = finish::check(input, records, authority)?;
        let model = input
            .translated
            .type_decls
            .get(parent.app)
            .and_then(Option::as_ref)
            .filter(|decl| decl.def_id == parent.app)
            .and_then(|decl| decl.kind["Struct"].get(field))
            .and_then(|field| field.pointer("/ty/Untagged/Adt/id"))
            .and_then(Value::as_u64)
            .and_then(|id| l::Id::try_from(id).ok())
            .ok_or("finish edit requires the original nominal Model field")?;
        let value = Host::new(input, source.value_host)?;
        Ok(Self {
            parent,
            model,
            element,
            closest,
            value,
            source,
        })
    }
}

pub(super) struct CheckedKeyboard {
    parent: Parent,
    key: Host,
    compare: Host,
    prevent: Host,
    source: keyboard::Witness,
    leaves: [l::Id; 3],
}

impl CheckedKeyboard {
    pub(super) fn source(&self) -> &keyboard::Witness {
        &self.source
    }

    pub(super) fn leaves(&self) -> [l::Id; 3] {
        self.leaves
    }

    pub(super) fn verify(
        input: &l::Source,
        records: &RecordContext<'_>,
        authority: keyboard::Authority<'_>,
    ) -> Result<Self> {
        let parent = Parent {
            app: authority.app,
            event: authority.event,
        };
        let leaves = [
            authority.key.def_id,
            authority.compare.def_id,
            authority.prevent.def_id,
        ];
        let source = keyboard::check(input, records, authority)?;
        Ok(Self {
            parent,
            key: Host::new(input, source.key_host)?,
            compare: Host::new(input, source.compare_host)?,
            prevent: Host::new(input, source.prevent_host)?,
            source,
            leaves,
        })
    }
}

struct Host {
    declaration: l::Id,
    symbol: String,
}

impl Host {
    fn new(input: &l::Source, declaration: l::Id) -> Result<Self> {
        let symbol = input
            .translated
            .fun_decls
            .get(declaration)
            .and_then(Option::as_ref)
            .filter(|decl| decl.def_id == declaration)
            .and_then(|decl| decl.body["Extern"]["symbol"].as_str())
            .ok_or("edit handler requires its original approved external symbol")?;
        Ok(Self {
            declaration,
            symbol: symbol.to_owned(),
        })
    }
}

pub(super) struct Bindings<'a> {
    pub(super) layouts: &'a BTreeMap<l::Id, c::RecordId>,
    pub(super) ordinary: &'a BTreeMap<l::Id, c::HostCapabilityId>,
    pub(super) callees: &'a BTreeMap<l::Id, c::FunctionId>,
}

impl Bindings<'_> {
    fn nominal(&self, id: l::Id) -> Result<c::RecordId> {
        self.layouts
            .get(&id)
            .copied()
            .ok_or_else(|| "edit handler missing its checked record layout".into())
    }

    fn private(&self, id: l::Id) -> Result<c::FunctionId> {
        self.callees
            .get(&id)
            .copied()
            .ok_or_else(|| "edit handler missing its checked private callee".into())
    }

    fn host(
        &self,
        source: &Host,
        parameters: &[c::Type],
        result: c::Type,
        effects: &Effects<'_>,
    ) -> Result<c::HostCapabilityId> {
        let id = *self
            .ordinary
            .get(&source.declaration)
            .ok_or("edit handler missing its checked ordinary host")?;
        if effects.capabilities.get(id.0).is_none_or(|bind| {
            bind.name != source.symbol || bind.parameters != parameters || bind.result != result
        }) || effects
            .abi
            .capabilities
            .iter()
            .any(|effect| effect.id == id)
        {
            return Err("edit handler checked host signature or identity mismatch".into());
        }
        Ok(id)
    }
}

struct Editing {
    app: c::RecordId,
    event: c::Type,
    field: usize,
}

impl Editing {
    fn bind(parent: &Parent, field: usize, bindings: &Bindings<'_>) -> Result<Self> {
        Ok(Self {
            app: bindings.nominal(parent.app)?,
            event: c::Type::Record(bindings.nominal(parent.event)?),
            field,
        })
    }

    fn input(&self) -> [c::Type; 2] {
        [external(self.app, RW), self.event]
    }

    fn write(&self, effects: &mut Effects<'_>) -> c::HostCapabilityId {
        effects.add(
            "write_editing",
            c::ExternalEffect::WriteDataField {
                record: self.app,
                field: self.field,
            },
            &[external(self.app, RW), OPTION],
            UNIT,
        )
    }

    fn share(&self, effects: &mut Effects<'_>) -> c::HostCapabilityId {
        effects.add(
            "share_editing_app",
            c::ExternalEffect::ShareRecord { record: self.app },
            &[external(self.app, RW)],
            external(self.app, RO),
        )
    }

    fn observation(&self) -> c::Type {
        c::Type::External(c::ExternalType::OptionalU32Observation {
            record: self.app,
            field: self.field,
        })
    }

    fn observe(&self, effects: &mut Effects<'_>) -> (c::HostCapabilityId, c::HostCapabilityId) {
        let optional = self.observation();
        let get = effects.add(
            "observe_editing",
            c::ExternalEffect::ReadOptionalU32Field {
                record: self.app,
                field: self.field,
                access: RW,
            },
            &[external(self.app, RW)],
            optional,
        );
        let empty = effects.add(
            "editing_absent",
            c::ExternalEffect::IsNullOptionalU32 {
                record: self.app,
                field: self.field,
            },
            &[optional],
            BOOL,
        );
        (get, empty)
    }
}

pub(super) fn lower_begin(
    checked: &CheckedBegin,
    binds: &Bindings<'_>,
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    let source = &checked.source;
    let editing = Editing::bind(&checked.parent, source.editing_field, binds)?;
    let matches = binds.private(source.matches)?;
    let target = binds.private(source.target_id)?;
    let apply = binds.private(source.apply)?;
    let write = editing.write(effects);
    let share = editing.share(effects);
    let input = editing.input();
    Ok(function(
        &input,
        vec![
            block(
                0,
                &input,
                vec![text(2, &source.selector), call(3, matches, &[1, 2])],
                branch(3, edge(1, &[0, 1]), edge(2, &[])),
            ),
            block(
                4,
                &input,
                vec![
                    call(6, target, &[5]),
                    host(7, write, &[4, 6]),
                    host(8, share, &[4]),
                    boolean(9, false),
                    call(10, apply, &[8, 9]),
                ],
                ret(10),
            ),
            empty(11),
        ],
    ))
}

pub(super) fn lower_finish(
    checked: &CheckedFinish,
    binds: &Bindings<'_>,
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    let source = &checked.source;
    let editing = Editing::bind(&checked.parent, source.editing_field, binds)?;
    let target = binds.private(source.target_id)?;
    let closest = binds.private(checked.closest)?;
    let edit = binds.private(source.edit)?;
    let apply = binds.private(source.apply)?;
    let value = binds.host(&checked.value, &[U32], OWNED, effects)?;
    let model = binds.nominal(checked.model)?;
    let element = c::Type::Record(binds.nominal(checked.element)?);
    let [app, event] = editing.input();
    let inputs = [app, event, BOOL];
    let observed_id = c::Type::External(c::ExternalType::U32Observation {
        record: editing.app,
        field: editing.field,
    });
    let (read, is_null) = editing.observe(effects);
    let payload = effects.add(
        "editing_payload",
        c::ExternalEffect::ReadOptionalU32Payload {
            record: editing.app,
            field: editing.field,
        },
        &[editing.observation()],
        observed_id,
    );
    let same = effects.add(
        "same_editing_id",
        c::ExternalEffect::CompareObservedU32 {
            op: c::Comparison::Equal,
        },
        &[U32, observed_id],
        BOOL,
    );
    let clear = editing.write(effects);
    let capture = effects.add(
        "capture_editing_model",
        c::ExternalEffect::CaptureRecord {
            record: editing.app,
            field: source.model_field,
            parent_access: RW,
            access: RW,
        },
        &[app],
        external(model, RW),
    );
    let share = editing.share(effects);

    Ok(function(
        &inputs,
        vec![
            block(
                0,
                &inputs,
                vec![host(3, read, &[0]), host(4, is_null, &[3])],
                branch(4, edge(7, &[]), edge(1, &[0, 1, 2])),
            ),
            block(
                5,
                &inputs,
                vec![
                    // The Some arm reads app.editing again. Cache only the payload,
                    // before any target or field host call can replace the wrapper.
                    host(8, read, &[5]),
                    host(9, payload, &[8]),
                    call(10, target, &[6]),
                ],
                c::Terminator::MatchOptionalRecord {
                    option: V(10),
                    some: edge(2, &[5, 6, 7, 9]),
                    none: edge(7, &[]),
                },
            ),
            block(
                11,
                &[U32, app, event, BOOL, observed_id],
                vec![host(16, same, &[11, 15])],
                branch(16, edge(3, &[12, 13, 14, 15]), edge(7, &[])),
            ),
            block(
                17,
                &[app, event, BOOL, observed_id],
                vec![text(21, &source.selector), call(22, closest, &[18, 21])],
                c::Terminator::MatchOptionalRecord {
                    option: V(22),
                    some: edge(4, &[17, 19, 20]),
                    none: edge(7, &[]),
                },
            ),
            block(
                23,
                &[element, app, BOOL, observed_id],
                vec![
                    instruction(
                        27,
                        c::Operation::OptionNone(c::OptionPayload::UInt(c::UInt::U32)),
                    ),
                    host(28, clear, &[24, 27]),
                    boolean(29, false),
                ],
                branch(25, edge(5, &[23, 24, 26]), edge(6, &[24, 29])),
            ),
            block(
                30,
                &[element, app, observed_id],
                vec![
                    handle(33, 30),
                    host(34, value, &[33]),
                    host(35, capture, &[31]),
                    view(36, 34),
                    call(37, edit, &[35, 32, 36]),
                ],
                c::Terminator::Jump(edge(6, &[31, 37])),
            ),
            block(
                38,
                &[app, BOOL],
                vec![host(40, share, &[38]), call(41, apply, &[40, 39])],
                ret(41),
            ),
            empty(42),
        ],
    ))
}

pub(super) fn lower_keyboard(
    checked: &CheckedKeyboard,
    binds: &Bindings<'_>,
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    let source = &checked.source;
    let editing = Editing::bind(&checked.parent, source.editing_field, binds)?;
    let matches = binds.private(source.matches)?;
    let finish = binds.private(source.finish)?;
    let key = binds.host(&checked.key, &[U32], OWNED, effects)?;
    let compare = binds.host(&checked.compare, &[STR, STR], BOOL, effects)?;
    let prevent = binds.host(&checked.prevent, &[U32], UNIT, effects)?;
    let (read, is_null) = editing.observe(effects);
    let input = editing.input();
    let [app, event] = input;
    // Keep the original event for prevent_default and finish_edit. Only
    // the key getter consumes the successful dynamic receiver.
    let mut read_key = params(8, &input);
    let (next, receiver, narrow) = if let Some(cast) = &source.narrow {
        let convert = binds.private(cast.function)?;
        read_key.insert(0, (V(33), c::Type::Record(binds.nominal(cast.record)?)));
        let conversion = block(
            30,
            &input,
            vec![call(32, convert, &[31])],
            c::Terminator::MatchOptionalRecord {
                option: V(32),
                some: edge(2, &[30, 31]),
                none: edge(5, &[]),
            },
        );
        (6, 33, Some(conversion))
    } else {
        (2, 9, None)
    };
    let mut blocks = vec![
        block(
            0,
            &input,
            vec![host(2, read, &[0]), host(3, is_null, &[2])],
            branch(3, edge(5, &[]), edge(1, &[0, 1])),
        ),
        block(
            4,
            &input,
            vec![text(6, &source.selector), call(7, matches, &[5, 6])],
            branch(7, edge(next, &[4, 5]), edge(5, &[])),
        ),
        c::Block {
            parameters: read_key,
            instructions: vec![
                handle(10, receiver),
                host(11, key, &[10]),
                view(12, 11),
                text(13, &source.keys[0]),
                host(14, compare, &[12, 13]),
                boolean(15, true),
            ],
            terminator: branch(14, edge(4, &[8, 9, 15]), edge(3, &[8, 9, 11])),
        },
        block(
            16,
            &[app, event, OWNED],
            vec![
                view(19, 18),
                text(20, &source.keys[1]),
                host(21, compare, &[19, 20]),
                boolean(22, false),
            ],
            branch(21, edge(4, &[16, 17, 22]), edge(5, &[])),
        ),
        block(
            23,
            &[app, event, BOOL],
            vec![
                handle(26, 24),
                host(27, prevent, &[26]),
                call(28, finish, &[23, 24, 25]),
            ],
            ret(28),
        ),
        empty(29),
    ];
    blocks.extend(narrow);
    Ok(function(&input, blocks))
}

fn external(record: c::RecordId, access: c::RecordAccess) -> c::Type {
    c::Type::External(c::ExternalType::Record { record, access })
}

fn function(parameters: &[c::Type], blocks: Vec<c::Block>) -> c::Function {
    c::Function {
        parameters: parameters.to_vec(),
        result: UNIT,
        blocks,
    }
}

fn block(
    start: usize,
    types: &[c::Type],
    instructions: Vec<c::Instruction>,
    terminator: c::Terminator,
) -> c::Block {
    c::Block {
        parameters: params(start, types),
        instructions,
        terminator,
    }
}

fn empty(id: usize) -> c::Block {
    block(
        0,
        &[],
        vec![instruction(id, c::Operation::Literal(c::Value::Unit))],
        ret(id),
    )
}

fn ret(id: usize) -> c::Terminator {
    c::Terminator::Return(V(id))
}

fn branch(id: usize, yes: c::Edge, no: c::Edge) -> c::Terminator {
    c::Terminator::Branch {
        condition: V(id),
        yes,
        no,
    }
}

fn handle(id: usize, record: usize) -> c::Instruction {
    instruction(
        id,
        c::Operation::RecordField {
            record: V(record),
            field: 0,
        },
    )
}

fn boolean(id: usize, value: bool) -> c::Instruction {
    instruction(id, c::Operation::Literal(c::Value::Bool(value)))
}

fn view(id: usize, value: usize) -> c::Instruction {
    instruction(id, c::Operation::StringAsStr(V(value)))
}

#[cfg(test)]
mod tests;
