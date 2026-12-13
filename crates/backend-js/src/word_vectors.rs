//! Each checked public invocation binds just its own JS array. The Core
//! kernel controls bounds, argument passing and ordering of host effects.
use super::*;
use core_ir::word_vectors::{Action, Effect, Element, Entry};
use js_tooling::{ArrayLength, SchemaType};

fn schema(element: Element) -> SchemaType {
    match element {
        Element::U32 => SchemaType::U32,
        Element::Bool => SchemaType::Bool,
    }
}

fn observation(
    m: &mut ModuleBuilder,
    receiver: &Symbol,
    lengths: &ArrayLength,
    kind: Effect,
    root: &Entry,
    name: &Symbol,
) -> Result<Stmt, LoweringError> {
    let arg = m.symbol("operand")?;
    let mut params = vec![];
    let mut body = vec![];
    match kind {
        Effect::Length => body.push(Stmt::return_(lengths.read(receiver))),
        Effect::Read | Effect::Remove => {
            // Core has compared the widened index to the full live length.
            // Only normalize the index here. Do not read length a second time.
            let index = m.numeric_index("index")?;
            let item = m.symbol("observed")?;
            body.push(if root.action() == Action::ReadArgument {
                Stmt::checked_word_index(&index, Expr::local(&arg))
            } else {
                Stmt::checked_index(&index, Expr::local(&arg), u32::MAX)
            });
            let observed = if kind == Effect::Remove {
                Expr::array_remove_one(receiver, &index)
            } else {
                Expr::indexed_read(receiver, &index)
            };
            body.push(Stmt::constant(&item, observed));
            body.push(Stmt::check_rust_value(
                schema(root.element()).predicate(&item),
            ));
            body.push(Stmt::return_(Expr::local(&item)));
            params.push(arg);
        }
        Effect::Push => {
            body.push(Stmt::expression(Expr::array_push_one(
                receiver,
                Expr::local(&arg),
            )));
            body.push(Stmt::return_(Expr::unit()));
            params.push(arg);
        }
    }
    Ok(Stmt::function(name, params, body))
}

pub fn lower(roots: &[Entry]) -> Result<GeneratedModule, LoweringError> {
    let profile = roots
        .first()
        .ok_or(LoweringError::UnsupportedSignature)?
        .core()
        .profile();
    let mut m = ModuleBuilder::new();
    let (lengths, length_guard) = match profile {
        core_ir::PointerWidth::Bits32 => ArrayLength::checked32(&mut m)?,
        core_ir::PointerWidth::Bits64 => ArrayLength::checked(&mut m)?,
    };
    let mut lists = BTreeMap::new();
    let mut decls = vec![length_guard];
    for root in roots {
        if let std::collections::btree_map::Entry::Vacant(slot) = lists.entry(root.element()) {
            let (list, guard) =
                SchemaType::vector_with_length(&mut m, &schema(root.element()), &lengths)?;
            slot.insert(list);
            decls.push(guard);
        }
    }
    let mut exports = vec![];
    for root in roots {
        let unit = root.core();
        // checked_index uses an exclusive u32 limit.
        if unit.profile() != profile
            || matches!(
                root.action(),
                Action::Read(u32::MAX) | Action::Remove(u32::MAX)
            )
        {
            return Err(LoweringError::UnsupportedSignature);
        }
        let entry = m.symbol("entry")?;
        let receiver = m.symbol("receiver")?;
        let mut params = vec![receiver.clone()];
        let mut args = vec![];
        let mut body = vec![Stmt::check_rust_value(
            lists[&root.element()].predicate(&receiver),
        )];
        if matches!(
            root.action(),
            Action::PushOwned | Action::PushBorrowed | Action::ReadArgument
        ) {
            let value = m.symbol("word")?;
            body.push(
                if root.action() == Action::ReadArgument || root.element() == Element::U32 {
                    Stmt::check_u32(&value)
                } else {
                    Stmt::check_bool(&value)
                },
            );
            args.push(Expr::local(&value));
            params.push(value);
        }
        let mut targets = host_imports::Targets {
            entries: BTreeMap::new(),
            wire: false,
            external: false,
            lengths: Default::default(),
        };
        for (i, &effect) in root.effects().iter().enumerate() {
            let op = m.symbol("observe")?;
            body.push(observation(&mut m, &receiver, &lengths, effect, root, &op)?);
            targets
                .entries
                .insert(i, host_imports::Target::WordVector(op, effect));
        }
        let kernel = scoped_kernel(&mut m, &unit.functions()[0], &mut body, &targets)?;
        let result = Expr::call(Expr::local(&kernel), args);
        if matches!(root.action(), Action::PushOwned | Action::ReturnOwned) {
            body.push(Stmt::expression(result));
            body.push(Stmt::return_(Expr::local(&receiver)));
        } else {
            body.push(Stmt::return_(result));
        }
        decls.push(Stmt::function(&entry, params, body));
        exports.push((unit.exports()[0].name.clone(), entry));
    }
    Ok(m.finish(vec![Stmt::function_group(decls)], exports)?)
}
