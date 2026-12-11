//! Checked target scheduling for a live readonly row consumed by DOM hosts.
use super::{Effects, RO, U32, call, edge, host, instruction, params, text};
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

fn update(
    layout: &Layout,
    targets: Targets,
    labels: Text<'_>,
    effects: &mut Effects<'_>,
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
    let mut checked = |name, capability, arguments: &[c::Type]| {
        effects.add(
            name,
            c::ExternalEffect::CallObservedPrimitive {
                checked_host: capability,
            },
            arguments,
            c::Type::Unit,
        )
    };
    let set_checked = checked("row_checked", targets.checked, &[U32, bool_field]);
    let set_attr = checked(
        "row_title_attribute",
        targets.attribute,
        &[U32, c::Type::Str, title_field],
    );
    let set_label = checked("row_label", targets.label, &[U32, title_field]);
    let set_value = checked("row_value", targets.value, &[U32, title_field]);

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
    blocks.push(c::Block {
        parameters: params(27, &chosen),
        instructions: vec![
            element_raw(31, 27, layout.raw),
            text(32, labels.class),
            host(33, targets.attribute, &[31, 32, 30]),
            host(34, title, &[28]),
            text(35, labels.checked_selector),
            call(36, targets.child, &[27, 35]),
            element_raw(37, 36, layout.raw),
            host(38, done, &[28]),
            host(39, set_checked, &[37, 38]),
            text(40, labels.aria_label),
            host(41, set_attr, &[37, 40, 34]),
            text(42, labels.label_selector),
            call(43, targets.child, &[27, 42]),
            element_raw(44, 43, layout.raw),
            host(45, set_label, &[44, 34]),
        ],
        terminator: c::Terminator::Branch {
            condition: c::ValueId(29),
            yes: edge(8, &[27, 34]),
            no: edge(9, &[45]),
        },
    });
    blocks.push(c::Block {
        parameters: params(46, &[element, title_field]),
        instructions: vec![
            text(48, labels.edit_selector),
            call(49, targets.child, &[46, 48]),
            element_raw(50, 49, layout.raw),
            host(51, set_value, &[50, 47]),
            host(52, targets.focus, &[50]),
        ],
        terminator: c::Terminator::Return(c::ValueId(52)),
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

fn create(recipe: CreateRow<'_>, effects: &mut Effects<'_>) -> c::Function {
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
    c::Function {
        parameters: vec![input],
        result: element,
        blocks: vec![c::Block {
            parameters: params(0, &[input]),
            instructions: vec![
                text(1, recipe.tag),
                host(2, recipe.create, &[1]),
                host(3, set_id, &[2, 0]),
                text(4, recipe.markup),
                host(5, recipe.set_markup, &[2, 4]),
                instruction(
                    6,
                    c::Operation::Record {
                        record: recipe.layout.element,
                        fields: vec![c::ValueId(2)],
                    },
                ),
            ],
            terminator: c::Terminator::Return(c::ValueId(6)),
        }],
    }
}

#[cfg(test)]
mod tests;
