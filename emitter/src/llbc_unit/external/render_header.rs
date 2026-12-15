//! Lower the witnessed private render header and pass its outputs to the row loop.
use super::{Effects, Result, U32, edge, host, instruction, word};
use crate::{
    llbc as l,
    scalar_core::{CallSignature, RecordContext, render_header::Header},
};
use core_ir as c;
use std::collections::BTreeMap;

struct Targets {
    required: c::FunctionId,
    optional: c::FunctionId,
    hidden: [c::HostCapabilityId; 3],
    checked: c::HostCapabilityId,
    number: c::HostCapabilityId,
    text: c::HostCapabilityId,
    attribute: c::HostCapabilityId,
    first_child: c::HostCapabilityId,
}

impl Targets {
    fn bind(
        source: &Header<'_>,
        element: c::RecordId,
        effect: c::Type,
        calls: &BTreeMap<l::Id, CallSignature>,
        records: &RecordContext<'_>,
    ) -> Result<Self> {
        let private = |declaration, parameters: &[c::Type], result| {
            let signature = calls
                .get(&declaration)
                .ok_or("render header missing its original checked helper")?;
            if signature.parameters != parameters || signature.result != result {
                return Err("render header checked helper signature mismatch");
            }
            Ok(signature.function)
        };
        let checked = |declaration, parameters: &[c::Type], result| {
            let signature = records
                .host_signatures
                .get(&declaration)
                .ok_or("render header missing its original approved host")?;
            if signature.parameters != parameters || signature.result != result {
                return Err("render header approved host signature mismatch");
            }
            Ok(signature.capability)
        };
        Ok(Self {
            required: private(
                source.required.declaration,
                &[c::Type::Str],
                c::Type::Record(element),
            )?,
            optional: private(
                source.required.optional_helper,
                &[U32],
                c::Type::OptionalRecord(element),
            )?,
            hidden: [
                checked(source.hidden[0].host, &[U32, c::Type::Bool], c::Type::Unit)?,
                checked(source.hidden[1].host, &[U32, c::Type::Bool], c::Type::Unit)?,
                checked(source.hidden[2].host, &[U32, c::Type::Bool], c::Type::Unit)?,
            ],
            checked: checked(source.toggle.host, &[U32, c::Type::Bool], c::Type::Unit)?,
            number: checked(source.number.host, &[U32, U32], c::Type::Unit)?,
            text: checked(source.suffix.host, &[U32, c::Type::Str], c::Type::Unit)?,
            attribute: checked(
                source.filters.set_attribute_host,
                &[U32, c::Type::Str, c::Type::Str],
                effect,
            )?,
            first_child: checked(source.list.host, &[U32], U32)?,
        })
    }
}

#[cfg(test)]
pub(super) fn lower(
    source: &Header<'_>,
    parameters: [c::Type; 5],
    rows_function: c::FunctionId,
    calls: &BTreeMap<l::Id, CallSignature>,
    records: &RecordContext<'_>,
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    lower_with_results(
        source,
        parameters,
        rows_function,
        None,
        calls,
        records,
        effects,
    )
}

pub(super) fn lower_with_results(
    source: &Header<'_>,
    parameters: [c::Type; 5],
    rows_function: c::FunctionId,
    results: Option<super::revised_renderer::Abi>,
    calls: &BTreeMap<l::Id, CallSignature>,
    records: &RecordContext<'_>,
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    let [
        U32,
        U32,
        filter @ c::Type::External(c::ExternalType::DataObservation { record, field }),
        rows @ c::Type::External(c::ExternalType::DetachedVector { .. }),
        editing @ c::Type::External(c::ExternalType::OptionalU32Observation { .. }),
    ] = parameters
    else {
        return Err("render header requires the original View continuation parameters".into());
    };
    let Some(c::Type::Enum(filter_layout)) = records
        .layouts
        .get(record.0)
        .and_then(|layout| layout.fields.get(field))
        .map(|field| field.ty)
    else {
        return Err("render header requires the original observed selector field".into());
    };
    let &element = records
        .ids
        .get(&source.element)
        .ok_or("render header missing Element layout")?;
    let Some(layout) = records.layouts.get(element.0) else {
        return Err("render header missing Element layout".into());
    };
    if !matches!(layout.fields.as_slice(), [field] if field.ty == U32) {
        return Err("render header requires a closed scalar Element handle".into());
    }
    let targets = Targets::bind(
        source,
        element,
        results.map_or(c::Type::Unit, |c| c.effect),
        calls,
        records,
    )?;
    let element = c::Type::Record(element);
    let state = [filter, rows, editing];
    let filter_match = effects.add(
        "render_filter_match",
        c::ExternalEffect::MatchesEnum { record, field },
        &[filter, c::Type::Enum(filter_layout)],
        c::Type::Bool,
    );

    let mut graph = Graph::default();
    let mut start = graph.block(parameters);
    let mut no_tasks = graph.block([U32, filter, rows, editing, element]);
    let mut some_tasks = graph.block([U32, filter, rows, editing, element]);
    let mut update_count = graph.block([U32, filter, rows, editing, element, c::Type::Bool]);
    let singular = graph.block(state);
    let plural = graph.block(state);
    let mut update_suffix = graph.block([filter, rows, editing, c::Type::Str]);
    let filters = source.filters.arms.each_ref().map(|arm| FilterBlocks {
        tag: arm.tag,
        selector: arm.selector,
        select: graph.block(state),
        selected: graph.block([filter, rows, editing, element]),
        unselected: graph.block([filter, rows, editing, element]),
        write: graph.block([
            filter,
            rows,
            editing,
            element,
            c::Type::Str,
            c::Type::Str,
            c::Type::Str,
            c::Type::Str,
        ]),
    });
    let mut list = graph.block(state);

    let [active, total, filter, rows, editing] = start.inputs;
    let zero = graph.emit(&mut start, |id| word(id, 0));
    let empty = graph.eq(&mut start, total, zero);
    for index in 0..3 {
        let node = graph.lookup(&mut start, targets.required, source.hidden[index].selector);
        let raw = graph.raw(&mut start, node);
        // The active/total comparison comes after the third required lookup.
        let hidden = if index < 2 {
            empty
        } else {
            graph.eq(&mut start, active, total)
        };
        graph.emit(&mut start, |id| {
            host(id, targets.hidden[index], &[raw, hidden])
        });
    }
    let toggle = graph.lookup(&mut start, targets.required, source.toggle.selector);
    let args = [active, filter, rows, editing, toggle];
    graph.define(
        start,
        branch(empty, no_tasks.edge(args), some_tasks.edge(args)),
    );

    let [active, filter, rows, editing, toggle] = no_tasks.inputs;
    let checked = graph.emit(&mut no_tasks, |id| {
        instruction(id, c::Operation::Literal(c::Value::Bool(false)))
    });
    graph.define(
        no_tasks,
        c::Terminator::Jump(update_count.edge([active, filter, rows, editing, toggle, checked])),
    );

    let [active, filter, rows, editing, toggle] = some_tasks.inputs;
    let zero = graph.emit(&mut some_tasks, |id| word(id, 0));
    let checked = graph.eq(&mut some_tasks, active, zero);
    graph.define(
        some_tasks,
        c::Terminator::Jump(update_count.edge([active, filter, rows, editing, toggle, checked])),
    );

    let [active, filter, rows, editing, toggle, checked] = update_count.inputs;
    let raw = graph.raw(&mut update_count, toggle);
    graph.emit(&mut update_count, |id| {
        host(id, targets.checked, &[raw, checked])
    });
    let strong = graph.lookup(&mut update_count, targets.required, source.number.selector);
    let raw = graph.raw(&mut update_count, strong);
    graph.emit(&mut update_count, |id| {
        host(id, targets.number, &[raw, active])
    });
    let one = graph.emit(&mut update_count, |id| word(id, 1));
    let exactly_one = graph.eq(&mut update_count, active, one);
    let args = [filter, rows, editing];
    graph.define(
        update_count,
        branch(exactly_one, singular.edge(args), plural.edge(args)),
    );

    for (mut spelling, suffix) in [(singular, source.singular), (plural, source.plural)] {
        let [filter, rows, editing] = spelling.inputs;
        let suffix = graph.text(&mut spelling, suffix);
        graph.define(
            spelling,
            c::Terminator::Jump(update_suffix.edge([filter, rows, editing, suffix])),
        );
    }
    let next = [filters[1].select.id, filters[2].select.id, list.id];
    let [filter, rows, editing, suffix] = update_suffix.inputs;
    let span = graph.lookup(&mut update_suffix, targets.required, source.suffix.selector);
    let raw = graph.raw(&mut update_suffix, span);
    graph.emit(&mut update_suffix, |id| {
        host(id, targets.text, &[raw, suffix])
    });
    graph.define(
        update_suffix,
        c::Terminator::Jump(filters[0].select.edge([filter, rows, editing])),
    );

    for (arm, next) in filters.into_iter().zip(next) {
        let FilterBlocks {
            tag,
            selector,
            mut select,
            selected,
            unselected,
            mut write,
        } = arm;
        let [filter, rows, editing] = select.inputs;
        // This strict comparison observes only the value already captured by
        // View. An unknown tag simply selects the unselected attribute pair.
        let tag = graph.emit(&mut select, |id| {
            instruction(
                id,
                c::Operation::EnumConstruct {
                    layout: filter_layout,
                    discriminant: tag,
                },
            )
        });
        let is_selected = graph.emit(&mut select, |id| host(id, filter_match, &[filter, tag]));
        let link = graph.lookup(&mut select, targets.required, selector);
        let args = [filter, rows, editing, link];
        graph.define(
            select,
            branch(is_selected, selected.edge(args), unselected.edge(args)),
        );

        for (mut variant, pairs) in [
            (selected, source.filters.selected),
            (unselected, source.filters.unselected),
        ] {
            let [filter, rows, editing, link] = variant.inputs;
            let [(first_key, first_value), (second_key, second_value)] =
                pairs.map(|(key, value)| {
                    (
                        graph.text(&mut variant, key),
                        graph.text(&mut variant, value),
                    )
                });
            let args = [
                filter,
                rows,
                editing,
                link,
                first_key,
                first_value,
                second_key,
                second_value,
            ];
            graph.define(variant, c::Terminator::Jump(write.edge(args)));
        }
        let [
            filter,
            rows,
            editing,
            link,
            first_key,
            first_value,
            second_key,
            second_value,
        ] = write.inputs;
        for (key, value) in [(first_key, first_value), (second_key, second_value)] {
            let raw = graph.raw(&mut write, link);
            let result = graph.emit(&mut write, |id| {
                host(id, targets.attribute, &[raw, key, value])
            });
            if let Some(contract) = results {
                graph.call(&mut write, contract.done, &[result]);
            }
        }
        graph.define(
            write,
            c::Terminator::Jump(edge(next, &[filter, rows, editing])),
        );
    }

    let [_filter, rows, editing] = list.inputs;
    let element = graph.lookup(&mut list, targets.required, source.list.selector);
    let raw = graph.raw(&mut list, element);
    let first = graph.emit(&mut list, |id| host(id, targets.first_child, &[raw]));
    let child = graph.call(&mut list, targets.optional, &[first]);
    let result = graph.call(&mut list, rows_function, &[element, child, rows, editing]);
    graph.define(list, c::Terminator::Return(c::ValueId(result)));
    Ok(c::Function {
        parameters: parameters.into(),
        result: c::Type::Unit,
        blocks: graph.finish(),
    })
}

fn branch(test: usize, yes: c::Edge, no: c::Edge) -> c::Terminator {
    c::Terminator::Branch {
        condition: c::ValueId(test),
        yes,
        no,
    }
}

struct FilterBlocks<'s> {
    tag: u32,
    selector: &'s str,
    select: Block<3>,
    selected: Block<4>,
    unselected: Block<4>,
    write: Block<8>,
}

struct Block<const N: usize> {
    id: usize,
    inputs: [usize; N],
    types: [c::Type; N],
    instructions: Vec<c::Instruction>,
}

impl<const N: usize> Block<N> {
    fn edge(&self, arguments: [usize; N]) -> c::Edge {
        edge(self.id, &arguments)
    }
}

#[derive(Default)]
struct Graph {
    next_value: usize,
    blocks: Vec<Option<c::Block>>,
}

impl Graph {
    fn fresh(&mut self) -> usize {
        let id = self.next_value;
        self.next_value += 1;
        id
    }

    fn block<const N: usize>(&mut self, types: [c::Type; N]) -> Block<N> {
        let id = self.blocks.len();
        self.blocks.push(None);
        Block {
            id,
            inputs: types.map(|_| self.fresh()),
            types,
            instructions: vec![],
        }
    }

    fn emit<const N: usize>(
        &mut self,
        block: &mut Block<N>,
        make: impl FnOnce(usize) -> c::Instruction,
    ) -> usize {
        let id = self.fresh();
        block.instructions.push(make(id));
        id
    }

    fn define<const N: usize>(&mut self, block: Block<N>, terminator: c::Terminator) {
        self.blocks[block.id] = Some(c::Block {
            parameters: block
                .inputs
                .map(c::ValueId)
                .into_iter()
                .zip(block.types)
                .collect(),
            instructions: block.instructions,
            terminator,
        });
    }

    fn finish(self) -> Vec<c::Block> {
        self.blocks
            .into_iter()
            .map(|block| block.expect("defined render header block"))
            .collect()
    }

    fn eq<const N: usize>(&mut self, block: &mut Block<N>, left: usize, right: usize) -> usize {
        self.emit(block, |id| {
            instruction(
                id,
                c::Operation::Compare {
                    ty: U32,
                    op: c::Comparison::Equal,
                    left: c::ValueId(left),
                    right: c::ValueId(right),
                },
            )
        })
    }

    fn text<const N: usize>(&mut self, block: &mut Block<N>, value: &str) -> usize {
        self.emit(block, |id| {
            instruction(id, c::Operation::Literal(c::Value::Str(value.into())))
        })
    }

    fn call<const N: usize>(
        &mut self,
        block: &mut Block<N>,
        function: c::FunctionId,
        args: &[usize],
    ) -> usize {
        self.emit(block, |id| {
            instruction(
                id,
                c::Operation::Call {
                    function,
                    arguments: args.iter().copied().map(c::ValueId).collect(),
                },
            )
        })
    }

    fn lookup<const N: usize>(
        &mut self,
        block: &mut Block<N>,
        required: c::FunctionId,
        selector: &str,
    ) -> usize {
        let text = self.text(block, selector);
        self.call(block, required, &[text])
    }

    fn raw<const N: usize>(&mut self, block: &mut Block<N>, element: usize) -> usize {
        self.emit(block, |id| {
            instruction(
                id,
                c::Operation::RecordField {
                    record: c::ValueId(element),
                    field: 0,
                },
            )
        })
    }
}

#[cfg(test)]
mod tests;
