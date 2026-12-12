//! Checked target scheduling for a live readonly row consumed by DOM hosts.
use super::revised_renderer::Abi;
use super::{Effects, RO, U32, call, edge, host, instruction, params, text};
use crate::scalar_core::render_header::{row::Producers, tail::Tail};
use core_ir as c;

struct Layout {
    element: c::RecordId,
    raw: usize,
    task: c::RecordId,
    done: usize,
    title: usize,
}

struct Targets {
    attribute: c::HostCapabilityId,
    checked: c::HostCapabilityId,
    label: c::HostCapabilityId,
    value: c::HostCapabilityId,
    focus: c::HostCapabilityId,
    child: c::FunctionId,
}

struct Text<'a> {
    /// Normal unfinished/finished, then editing unfinished/finished.
    classes: [&'a str; 4],
    class: &'a str,
    checked_selector: &'a str,
    aria_label: &'a str,
    label_selector: &'a str,
    edit_selector: &'a str,
}

fn element_raw(id: usize, value: usize, field: usize) -> c::Instruction {
    instruction(
        id,
        c::Operation::RecordField {
            record: c::ValueId(value),
            field,
        },
    )
}

#[cfg(test)]
fn update(
    layout: &Layout,
    targets: Targets,
    labels: Text<'_>,
    effects: &mut Effects<'_>,
) -> c::Function {
    update_with_results(layout, targets, labels, effects, None)
}

fn update_with_results(
    layout: &Layout,
    targets: Targets,
    labels: Text<'_>,
    effects: &mut Effects<'_>,
    abi: Option<Abi>,
) -> c::Function {
    let element = c::Type::Record(layout.element);
    let task = c::Type::External(c::ExternalType::Record {
        record: layout.task,
        access: RO,
    });
    let observation = |field| {
        c::Type::External(c::ExternalType::DataObservation {
            record: layout.task,
            field,
        })
    };
    let mut read = |name, field| {
        effects.add(
            name,
            c::ExternalEffect::ReadDataField {
                record: layout.task,
                field,
                access: RO,
            },
            &[task],
            observation(field),
        )
    };
    let done = read("row_done", layout.done);
    let title = read("row_title", layout.title);
    let bool_field = observation(layout.done);
    let title_field = observation(layout.title);
    let truthy = effects.add(
        "row_done_truthy",
        c::ExternalEffect::TruthyBool {
            record: layout.task,
            field: layout.done,
        },
        &[bool_field],
        c::Type::Bool,
    );
    let mut checked = |name, capability, arguments: &[c::Type], result| {
        effects.add(
            name,
            c::ExternalEffect::CallObservedPrimitive {
                checked_host: capability,
            },
            arguments,
            result,
        )
    };
    let set_checked = checked(
        "row_checked",
        targets.checked,
        &[U32, bool_field],
        c::Type::Unit,
    );
    let set_attr = checked(
        "row_title_attribute",
        targets.attribute,
        &[U32, c::Type::Str, title_field],
        abi.map_or(c::Type::Unit, |c| c.effect),
    );
    let set_label = checked(
        "row_label",
        targets.label,
        &[U32, title_field],
        c::Type::Unit,
    );
    let set_value = checked(
        "row_value",
        targets.value,
        &[U32, title_field],
        c::Type::Unit,
    );

    let original = [element, task, c::Type::Bool];
    let choose = [element, task, c::Type::Bool];
    let chosen = [element, task, c::Type::Bool, c::Type::Str];
    let mut blocks = vec![
        c::Block {
            parameters: params(0, &original),
            instructions: vec![host(3, done, &[1]), host(4, truthy, &[3])],
            terminator: c::Terminator::Branch {
                condition: c::ValueId(2),
                yes: edge(2, &[0, 1, 4]),
                no: edge(1, &[0, 1, 4]),
            },
        },
        c::Block {
            parameters: params(5, &choose),
            instructions: vec![],
            terminator: c::Terminator::Branch {
                condition: c::ValueId(7),
                yes: edge(4, &[5, 6]),
                no: edge(3, &[5, 6]),
            },
        },
        c::Block {
            parameters: params(8, &choose),
            instructions: vec![],
            terminator: c::Terminator::Branch {
                condition: c::ValueId(10),
                yes: edge(6, &[8, 9]),
                no: edge(5, &[8, 9]),
            },
        },
    ];
    for (class, name) in labels.classes.into_iter().enumerate() {
        let id = 11 + 4 * class;
        blocks.push(c::Block {
            parameters: params(id, &[element, task]),
            instructions: vec![
                instruction(id + 2, c::Operation::Literal(c::Value::Bool(class >= 2))),
                text(id + 3, name),
            ],
            terminator: c::Terminator::Jump(edge(7, &[id, id + 1, id + 2, id + 3])),
        });
    }
    let mut write = vec![
        element_raw(31, 27, layout.raw),
        text(32, labels.class),
        host(33, targets.attribute, &[31, 32, 30]),
    ];
    if let Some(contract) = abi {
        write.push(call(54, contract.done, &[33]));
    }
    write.extend([
        host(34, title, &[28]),
        text(35, labels.checked_selector),
        call(36, targets.child, &[27, 35]),
        element_raw(37, 36, layout.raw),
        host(38, done, &[28]),
        host(39, set_checked, &[37, 38]),
        text(40, labels.aria_label),
        host(41, set_attr, &[37, 40, 34]),
    ]);
    if let Some(contract) = abi {
        write.push(call(55, contract.done, &[41]));
    }
    write.extend([
        text(42, labels.label_selector),
        call(43, targets.child, &[27, 42]),
        element_raw(44, 43, layout.raw),
        host(45, set_label, &[44, 34]),
    ]);
    blocks.push(c::Block {
        parameters: params(27, &chosen),
        instructions: write,
        terminator: c::Terminator::Branch {
            condition: c::ValueId(29),
            yes: edge(8, &[27, 34]),
            no: edge(9, &[45]),
        },
    });
    let mut edit = vec![
        text(48, labels.edit_selector),
        call(49, targets.child, &[46, 48]),
        element_raw(50, 49, layout.raw),
        host(51, set_value, &[50, 47]),
        host(52, targets.focus, &[50]),
    ];
    let end = if let Some(contract) = abi {
        edit.push(call(56, contract.done, &[52]));
        for (i, value) in contract.options.into_iter().enumerate() {
            edit.push(super::word(57 + i, value));
        }
        edit.push(host(61, contract.scroll, &[50, 57, 58, 59, 60]));
        61
    } else {
        52
    };
    blocks.push(c::Block {
        parameters: params(46, &[element, title_field]),
        instructions: edit,
        terminator: c::Terminator::Return(c::ValueId(end)),
    });
    blocks.push(c::Block {
        parameters: params(53, &[c::Type::Unit]),
        instructions: vec![],
        terminator: c::Terminator::Return(c::ValueId(53)),
    });
    c::Function {
        parameters: original.to_vec(),
        result: c::Type::Unit,
        blocks,
    }
}

struct CreateRow<'a> {
    layout: &'a Layout,
    id_field: usize,
    tag: &'a str,
    markup: &'a str,
    create: c::HostCapabilityId,
    set_id: c::HostCapabilityId,
    set_markup: c::HostCapabilityId,
}

#[cfg(test)]
fn create(recipe: CreateRow<'_>, effects: &mut Effects<'_>) -> c::Function {
    create_with_results(recipe, effects, None)
}
fn create_with_results(
    recipe: CreateRow<'_>,
    effects: &mut Effects<'_>,
    abi: Option<Abi>,
) -> c::Function {
    let element = c::Type::Record(recipe.layout.element);
    let input = c::Type::External(c::ExternalType::U32Observation {
        record: recipe.layout.task,
        field: recipe.id_field,
    });
    let set_id = effects.add(
        "set_late_row_id",
        c::ExternalEffect::CallObservedPrimitive {
            checked_host: recipe.set_id,
        },
        &[U32, input],
        c::Type::Unit,
    );
    let mut start = vec![text(1, recipe.tag), host(2, recipe.create, &[1])];
    let (raw, id, base) = if abi.is_some() { (3, 4, 5) } else { (2, 0, 3) };
    let mut write = vec![
        host(base, set_id, &[raw, id]),
        text(base + 1, recipe.markup),
        host(base + 2, recipe.set_markup, &[raw, base + 1]),
        instruction(
            base + 3,
            c::Operation::Record {
                record: recipe.layout.element,
                fields: vec![c::ValueId(raw)],
            },
        ),
    ];
    let end = c::Terminator::Return(c::ValueId(base + 3));
    let blocks = if let Some(contract) = abi {
        vec![
            c::Block {
                parameters: params(0, &[input]),
                instructions: start,
                terminator: c::Terminator::MatchResult {
                    result: c::ValueId(2),
                    ok: edge(1, &[0]),
                    err: edge(2, &[]),
                },
            },
            c::Block {
                parameters: params(3, &[U32, input]),
                instructions: write,
                terminator: end,
            },
            c::Block {
                parameters: params(9, &[contract.error]),
                instructions: vec![],
                terminator: c::Terminator::Trap(c::Trap::Explicit),
            },
        ]
    } else {
        start.append(&mut write);
        vec![c::Block {
            parameters: params(0, &[input]),
            instructions: start,
            terminator: end,
        }]
    };
    c::Function {
        parameters: vec![input],
        result: element,
        blocks,
    }
}

pub(super) fn lower_producers(
    source: &Producers<'_>,
    tail: &Tail,
    child: c::FunctionId,
    abi: Option<Abi>,
    update_id: c::FunctionId,
    records: &crate::scalar_core::RecordContext<'_>,
    effects: &mut Effects<'_>,
) -> super::Result<[c::Function; 2]> {
    let record = |id| {
        records
            .ids
            .get(&id)
            .copied()
            .ok_or("live DOM row is missing a declared layout")
    };
    let host = |id, parameters: &[c::Type], result| {
        let signature = records
            .host_signatures
            .get(&id)
            .ok_or("missing approved row host")?;
        if signature.parameters != parameters || signature.result != result {
            return Err("live DOM row approved host signature mismatch");
        }
        Ok(signature.capability)
    };
    let element = record(source.new.element)?;
    let task = record(source.update.task)?;
    if source.update.task != tail.row
        || !matches!(records.layouts[element.0].fields.as_slice(), [field] if field.ty == U32)
    {
        return Err("live DOM row requires its checked Task and scalar Element layouts".into());
    }
    let layout = Layout {
        element,
        raw: 0,
        task,
        done: source.update.done_field,
        title: source.update.title_field,
    };
    let text_ty = c::Type::Str;
    let unit_ty = c::Type::Unit;
    let effect = abi.map_or(unit_ty, |a| a.effect);
    let make = create_with_results(
        CreateRow {
            layout: &layout,
            id_field: tail.id_field,
            tag: source.new.tag,
            markup: source.new.markup,
            create: host(
                source.new.create.host,
                &[text_ty],
                abi.map_or(U32, |a| a.word),
            )?,
            set_id: host(source.new.set_id.host, &[U32, U32], unit_ty)?,
            set_markup: host(source.new.set_markup.host, &[U32, text_ty], unit_ty)?,
        },
        effects,
        abi,
    );
    let original = &source.update;
    let [[editing_done, editing_undone], [done, undone]] = original.classes;
    if original.class.host != original.label_attribute.host {
        return Err("live DOM row must use its original checked attribute host".into());
    }
    effects.function = update_id;
    let row = update_with_results(
        &layout,
        Targets {
            attribute: host(original.class.host, &[U32, text_ty, text_ty], effect)?,
            checked: host(original.checked.host, &[U32, c::Type::Bool], unit_ty)?,
            label: host(original.label_text.host, &[U32, text_ty], unit_ty)?,
            value: host(original.edit_value.host, &[U32, text_ty], unit_ty)?,
            focus: host(original.focus.host, &[U32], effect)?,
            child,
        },
        Text {
            classes: [undone, done, editing_undone, editing_done],
            class: original.class_key,
            checked_selector: original.toggle.selector,
            aria_label: original.label_key,
            label_selector: original.label.selector,
            edit_selector: original.edit.selector,
        },
        effects,
        abi,
    );
    Ok([make, row])
}

#[cfg(test)]
mod tests;
