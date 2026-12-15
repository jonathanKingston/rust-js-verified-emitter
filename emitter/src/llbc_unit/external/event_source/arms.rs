//! Discover exact direct event arms from the checked dispatch and its callees.
use super::{
    super::{change_click, edits, submit},
    GRAPH, Graph, Result, body, last_call,
};
use crate::{
    llbc as l,
    llbc_host_capabilities::{self, ResolvedCapability},
    scalar_core::{
        RecordContext,
        dispatch_prefix::direct_arms::{self, Dispatch},
        owned_text::projected_mut::{
            change_click::Authority,
            edits::{begin, finish, keyboard, model_title},
        },
        promoted_str, readonly_host_leaf,
        vectors::bounded_map::{indexed_removal, set_all},
    },
};
use std::collections::BTreeSet;

pub(in crate::llbc_unit) mod registered;

type Removal = indexed_removal::change::Wrapper;

pub(in crate::llbc_unit::external) struct Arms {
    pub(in crate::llbc_unit::external) submit: Tagged<submit::Checked>,
    pub(in crate::llbc_unit::external) change: Tagged<change_click::Checked>,
    pub(in crate::llbc_unit::external) click: Tagged<change_click::Checked>,
    pub(in crate::llbc_unit::external) begin: Tagged<edits::CheckedBegin>,
    pub(in crate::llbc_unit::external) finish: Tagged<edits::CheckedFinish>,
    pub(in crate::llbc_unit::external) keyboard: Tagged<edits::CheckedKeyboard>,
    pub(in crate::llbc_unit::external) helpers: Helpers,
    pub(in crate::llbc_unit::external) mutations: Mutations,
    pub(in crate::llbc_unit::external) ordinary_hosts: BTreeSet<l::Id>,
}

pub(in crate::llbc_unit::external) struct Tagged<T> {
    pub(in crate::llbc_unit::external) tag: u32,
    pub(in crate::llbc_unit::external) declaration: l::Id,
    pub(in crate::llbc_unit::external) literal: Option<bool>,
    pub(in crate::llbc_unit::external) checked: T,
}

pub(in crate::llbc_unit::external) struct Helpers {
    pub(in crate::llbc_unit::external) closest: l::Id,
    pub(in crate::llbc_unit::external) matches: l::Id,
    pub(in crate::llbc_unit::external) target_id: l::Id,
    pub(in crate::llbc_unit::external) id: l::Id,
}

pub(in crate::llbc_unit::external) struct Mutations {
    pub(in crate::llbc_unit::external) set_all_declaration: l::Id,
    pub(in crate::llbc_unit::external) set_all: set_all::Witness,
    pub(in crate::llbc_unit::external) clear_declaration: l::Id,
    pub(in crate::llbc_unit::external) clear: indexed_removal::Clear,
    pub(in crate::llbc_unit::external) id_change: indexed_removal::change::Change,
    pub(in crate::llbc_unit::external) toggle: Removal,
    pub(in crate::llbc_unit::external) remove: Removal,
    pub(in crate::llbc_unit::external) model_title: model_title::Witness,
}

struct Branch<'s> {
    tag: u32,
    literal: Option<bool>,
    declaration: &'s l::Declaration,
    calls: Vec<l::Id>,
}

impl Branch<'_> {
    fn tagged<T>(&self, checked: T) -> Tagged<T> {
        Tagged {
            tag: self.tag,
            declaration: self.declaration.def_id,
            literal: self.literal,
            checked,
        }
    }

    fn selectors<'s>(&self, records: &RecordContext<'s>) -> Result<Vec<&'s str>> {
        selectors(self.declaration, records)
    }
}

fn selectors<'s>(
    declaration: &l::Declaration,
    records: &RecordContext<'s>,
) -> Result<Vec<&'s str>> {
    let original = structured(declaration)?;
    let mut strings = vec![];
    each_statement(&original.body, &mut |statement| {
        if let l::StatementKind::Assign(_, l::Rvalue::Ref(borrow)) = &statement.kind
            && let Ok(literal) = promoted_str::literal(borrow, records)
        {
            strings.push(literal);
        }
    });
    Ok(strings)
}

fn structured(declaration: &l::Declaration) -> Result<l::StructuredBody> {
    match serde_json::from_value(declaration.body.clone()) {
        Ok(l::Body::Structured(body)) => Ok(body),
        _ => Err(GRAPH.into()),
    }
}

fn each_statement(block: &l::Block, visit: &mut impl FnMut(&l::Statement)) {
    for statement in &block.statements {
        visit(statement);
        match &statement.kind {
            l::StatementKind::Switch(dispatch) => {
                for branch in &dispatch.branches {
                    each_statement(branch, visit);
                }
            }
            l::StatementKind::Loop(body) => each_statement(body, visit),
            _ => {}
        }
    }
}

fn calls(declaration: &l::Declaration) -> Result<Vec<l::Id>> {
    let original = structured(declaration)?;
    let mut calls = vec![];
    each_statement(&original.body, &mut |statement| {
        if let l::StatementKind::Call(call) = &statement.kind {
            let l::Function::Regular(reference) = &call.call.func;
            let l::FunctionKind::Fun(id) = reference.kind;
            calls.push(id);
        }
    });
    Ok(calls)
}

fn unique<T>(mut values: impl Iterator<Item = T>) -> Result<T> {
    let one = values.next().ok_or(GRAPH)?;
    if values.next().is_some() {
        return Err(GRAPH.into());
    }
    Ok(one)
}

fn host<'a>(approved: &'a [ResolvedCapability], symbol: &str) -> Result<&'a ResolvedCapability> {
    unique(approved.iter().filter(|entry| entry.symbol == symbol))
}

fn leaf(
    source: &l::Source,
    declaration: &l::Declaration,
    approved: &[ResolvedCapability],
    symbol: &str,
    records: &RecordContext<'_>,
) -> Result<readonly_host_leaf::Leaf> {
    let selected = readonly_host_leaf::check(source, declaration, records)?;
    if selected.host != host(approved, symbol)?.declaration {
        return Err(GRAPH.into());
    }
    Ok(selected)
}

pub(in crate::llbc_unit::external) fn check(
    source: &l::Source,
    dispatch: &Dispatch,
    records: &RecordContext<'_>,
    approved: &[ResolvedCapability],
    apply_decl_id: l::Id,
    required_helper_id: l::Id,
) -> Result<Arms> {
    let graph = Graph::new(source)?;
    if dispatch.direct.len() != 6
        || direct_arms::check(source, graph.get(dispatch.prefix.function)?)? != *dispatch
    {
        return Err(GRAPH.into());
    }
    let branches: Vec<_> = dispatch
        .direct
        .iter()
        .map(|(&tag, direct)| {
            let declaration = graph.get(direct.declaration)?;
            Ok(Branch {
                tag,
                literal: direct.literal,
                declaration,
                calls: calls(declaration)?,
            })
        })
        .collect::<Result<_>>()?;
    let apply = graph.get(apply_decl_id)?;
    let renderer = last_call(body(apply)?)?;
    let apply_flow = llbc_host_capabilities::apply::check(
        source,
        apply_decl_id,
        renderer,
        host(approved, "dom_write_json")?,
        records,
    )?;
    let model_field = apply_flow.render_model.field;
    let editing_field = apply_flow.render_editing.field;
    let app = dispatch.prefix.record;
    let event = dispatch.prefix.event_nominal;

    check_bodies(
        source,
        records,
        approved,
        branches,
        BodyRoles {
            app,
            event,
            model_field,
            editing_field,
            apply_decl_id,
            required_helper_id,
            registered: false,
        },
    )
}

struct BodyRoles {
    app: l::Id,
    event: l::Id,
    model_field: usize,
    editing_field: usize,
    apply_decl_id: l::Id,
    required_helper_id: l::Id,
    registered: bool,
}

fn check_bodies(
    source: &l::Source,
    records: &RecordContext<'_>,
    approved: &[ResolvedCapability],
    branches: Vec<Branch<'_>>,
    roles: BodyRoles,
) -> Result<Arms> {
    let BodyRoles {
        app,
        event,
        model_field,
        editing_field,
        apply_decl_id,
        required_helper_id,
        registered,
    } = roles;
    let graph = Graph::new(source)?;
    let apply = graph.get(apply_decl_id)?;
    let required = graph.get(required_helper_id)?;
    if branches.len() != 6 {
        return Err(GRAPH.into());
    }
    // The only direct arm with a Boolean parameter links the shared target,
    // readonly Element lookup and private edit path. The exact witnesses
    // below authenticate the complete bodies after discovering these roles.
    let finish = unique(branches.iter().filter(|b| b.literal.is_some()))?;
    let [target_id, closest, value, str_view, editor, finish_apply] = values(&finish.calls)?;
    let closest_decl = graph.get(closest)?;
    let closest_host = host(approved, "dom_closest")?.declaration;
    let element = if registered {
        let lookup = readonly_host_leaf::lookup::checked(source, closest_decl, records)?;
        if lookup.receiver != event || lookup.host != closest_host {
            return Err(GRAPH.into());
        }
        lookup.element
    } else {
        let closest_leaf = leaf(source, closest_decl, approved, "dom_closest", records)?;
        let readonly_host_leaf::Output::OptionalRecord { record, .. } = closest_leaf.result else {
            return Err(GRAPH.into());
        };
        record
    };
    let target_decl = graph.get(target_id)?;
    let [id_closest, id] = values(&calls(target_decl)?)?;
    if id_closest != closest || finish_apply != apply_decl_id {
        return Err(GRAPH.into());
    }
    let id_leaf = leaf(source, graph.get(id)?, approved, "dom_get_id", records)?;
    let value_decl = graph.get(value)?;
    let value_leaf = leaf(source, value_decl, approved, "dom_value", records)?;
    let begin = unique(branches.iter().filter(|b| {
        matches!(b.calls.as_slice(), [_,target,apply] if *target==target_id && *apply==apply_decl_id)
    }))?;
    let [matches, _, _] = values(&begin.calls)?;
    let matches_decl = graph.get(matches)?;
    if calls(matches_decl)? != [closest] {
        return Err(GRAPH.into());
    }
    let helpers = Helpers {
        closest,
        matches,
        target_id,
        id,
    };

    let change = unique(branches.iter().filter(|b| matches!(b.calls.as_slice(),
        [nearest,_,_,apply,matching,target,_,again]
            if (*nearest,*apply,*matching,*target,*again)==(closest,apply_decl_id,matches,target_id,apply_decl_id))))?;
    let [_, checked, set_all_id, _, _, _, toggle, _] = values(&change.calls)?;
    let checked_leaf = leaf(
        source,
        graph.get(checked)?,
        approved,
        "dom_checked",
        records,
    )?;
    let click = unique(branches.iter().filter(|b| matches!(b.calls.as_slice(),
        [first,second,target,_,apply,_,again]
            if (*first,*second,*target,*apply,*again)==(matches,matches,target_id,apply_decl_id,apply_decl_id))))?;
    let [_, _, _, remove, _, clear_id, _] = values(&click.calls)?;
    let [change_id] = values(&calls(graph.get(toggle)?)?)?;
    if calls(graph.get(remove)?)? != [change_id] {
        return Err(GRAPH.into());
    }
    let authority = Authority {
        caller: change.declaration.def_id,
        app,
        event,
        model_field,
        closest,
        matches,
        target: target_id,
        apply: apply_decl_id,
        id_change: change_id,
        primary: set_all_id,
        by_id: toggle,
    };
    let checked_change = change_click::Checked::verify_change(source, records, authority, checked)?;
    let checked_click = change_click::Checked::verify_click(
        source,
        records,
        Authority {
            caller: click.declaration.def_id,
            primary: clear_id,
            by_id: remove,
            ..authority
        },
    )?;

    let submit_arm = unique(branches.iter().filter(|b| {
        matches!(b.calls.as_slice(),
        [_,prepare,read,view,_,_,apply]
            if (*prepare,*read,*view,*apply)==(required_helper_id,value,str_view,apply_decl_id))
    }))?;
    let [prevent, _, _, _, append, set_value, _] = values(&submit_arm.calls)?;
    let prevent_leaf = leaf(
        source,
        graph.get(prevent)?,
        approved,
        "dom_prevent_default",
        records,
    )?;
    let set_leaf = leaf(
        source,
        graph.get(set_value)?,
        approved,
        "dom_set_value",
        records,
    )?;
    let [submit_selector, _] = values(&submit_arm.selectors(records)?)?;
    let submit = submit::Checked::verify(
        source,
        records,
        crate::scalar_core::owned_text::projected_mut::submit::Authority {
            callee: submit_arm.declaration,
            app,
            event,
            model_field,
            prevent: graph.get(prevent)?,
            required,
            read_value: value_decl,
            model_update: graph.get(append)?,
            clear: graph.get(set_value)?,
            apply,
            selector: submit_selector,
        },
    )?;
    let [begin_selector] = values(&begin.selectors(records)?)?;
    let checked_begin = edits::CheckedBegin::verify(
        source,
        records,
        begin::Authority {
            handler: begin.declaration,
            matches: matches_decl,
            target_id: target_decl,
            apply,
            app,
            event,
            editing_field,
            selector: begin_selector,
        },
    )?;
    let [finish_selector] = values(&finish.selectors(records)?)?;
    let checked_finish = edits::CheckedFinish::verify(
        source,
        records,
        finish::Authority {
            handler: finish.declaration,
            target_id: target_decl,
            closest: closest_decl,
            read_value: value_decl,
            edit: graph.get(editor)?,
            apply,
            app,
            event,
            element,
            editing_field,
            model_field,
            selector: finish_selector,
        },
    )?;

    let keyboard = unique(branches.iter().filter(|b|
        matches!(b.calls.as_slice(),
        [matching,conversion @ ..,_,view,compare,stop,finalize,view_again,compare_again,stop_again,finalize_again]
            if conversion.len()==usize::from(registered) && *matching==matches && *view==str_view && *view_again==str_view && compare==compare_again
                && *stop==prevent && *stop_again==prevent && *finalize==finish.declaration.def_id
                && *finalize_again==finish.declaration.def_id)))?;
    let [_, conversion @ .., key, _, compare, _, _, _, _, _, _] = keyboard.calls.as_slice() else {
        return Err(GRAPH.into());
    };
    let narrow = conversion.first().map(|id| graph.get(*id)).transpose()?;
    if let Some(d) = narrow {
        leaf(source, d, approved, "dom_keyboard_event", records)?;
    }
    let (key, compare) = (*key, *compare);
    let key_leaf = leaf(source, graph.get(key)?, approved, "dom_key", records)?;
    let [keyboard_selector, first, second] = values(&keyboard.selectors(records)?)?;
    let checked_keyboard = edits::CheckedKeyboard::verify(
        source,
        records,
        keyboard::Authority {
            handler: keyboard.declaration,
            narrow,
            matches: matches_decl,
            key: graph.get(key)?,
            compare: graph.get(compare)?,
            prevent: graph.get(prevent)?,
            finish: finish.declaration,
            app,
            event,
            editing_field,
            selector: keyboard_selector,
            keys: [first, second],
        },
    )
    .map_err(|reason| format!("keyboard: {reason}"))?;
    let compare_host = host(approved, "dom_text_eq")?.declaration;
    if calls(graph.get(compare)?)? != [compare_host] {
        return Err(GRAPH.into());
    }

    let roles = [submit_arm, change, click, begin, finish, keyboard];
    if roles.iter().map(|b| b.tag).collect::<BTreeSet<_>>().len() != roles.len()
        || roles
            .iter()
            .map(|b| b.declaration.def_id)
            .collect::<BTreeSet<_>>()
            .len()
            != roles.len()
    {
        return Err(GRAPH.into());
    }
    let mutation = mutations(
        source,
        &graph,
        records,
        MutationIds {
            set_all: set_all_id,
            clear: clear_id,
            id_change: change_id,
            toggle,
            remove,
            editor,
        },
    )?;
    if mutation.id_change.vector_field != submit.source.append.vector_field {
        return Err(GRAPH.into());
    }
    Ok(Arms {
        submit: submit_arm.tagged(submit),
        change: change.tagged(checked_change),
        click: click.tagged(checked_click),
        begin: begin.tagged(checked_begin),
        finish: finish.tagged(checked_finish),
        keyboard: keyboard.tagged(checked_keyboard),
        helpers,
        mutations: mutation,
        ordinary_hosts: [
            closest_host,
            id_leaf.host,
            checked_leaf.host,
            value_leaf.host,
            prevent_leaf.host,
            set_leaf.host,
            key_leaf.host,
            compare_host,
        ]
        .into(),
    })
}

fn values<const N: usize, T: Copy>(values: &[T]) -> Result<[T; N]> {
    values.try_into().map_err(|_| GRAPH.into())
}

struct MutationIds {
    set_all: l::Id,
    clear: l::Id,
    id_change: l::Id,
    toggle: l::Id,
    remove: l::Id,
    editor: l::Id,
}

fn mutations(
    source: &l::Source,
    graph: &Graph<'_>,
    records: &RecordContext<'_>,
    ids: MutationIds,
) -> Result<Mutations> {
    let set_all = set_all::check(source, ids.set_all)?;
    let clear = indexed_removal::clear(source, ids.clear)?;
    let id_change = indexed_removal::change::change(source, ids.id_change)?;
    let shared = (id_change.model, id_change.task, id_change.vector_field);
    if (set_all.model, set_all.task, set_all.vector_field) != shared
        || (clear.model, clear.task, clear.vector_field) != shared
        || set_all.item_field != clear.search.field
        || set_all.item_field != id_change.toggle_field
    {
        return Err(GRAPH.into());
    }
    let task = unique(
        source
            .translated
            .type_decls
            .iter()
            .flatten()
            .filter(|decl| decl.def_id == id_change.task),
    )?;
    let fields = task.kind["Struct"].as_array().ok_or(GRAPH)?;
    let title_field = unique(fields.iter().enumerate().filter_map(|(field, entry)| {
        let ty = serde_json::from_value::<l::Untagged<l::Type>>(entry["ty"].clone()).ok()?;
        records.owned_text.is_string(ty.get()).then_some(field)
    }))?;
    let model_title = model_title::check(
        source,
        records,
        model_title::Authority {
            editor: graph.get(ids.editor)?,
            remove: graph.get(ids.remove)?,
            model: id_change.model,
            task: id_change.task,
            vector_field: id_change.vector_field,
            id_field: id_change.search.field,
            title_field,
        },
    )?;
    let toggle = indexed_removal::change::wrapper(source, ids.toggle, &id_change, false)?;
    let remove = indexed_removal::change::wrapper(source, ids.remove, &id_change, true)?;
    Ok(Mutations {
        set_all_declaration: ids.set_all,
        set_all,
        clear_declaration: ids.clear,
        clear,
        id_change,
        toggle,
        remove,
        model_title,
    })
}

#[cfg(test)]
mod tests;
