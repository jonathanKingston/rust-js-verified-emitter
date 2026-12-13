//! Each checked public invocation binds just its own JS array. The Core
//! kernel controls bounds, argument passing and ordering of host effects.
use super::*;
use core_ir::word_vectors::{Action, Effect, Entry};
use js_tooling::{ArrayLength, SchemaType};

fn observation(
    m: &mut ModuleBuilder,
    receiver: &Symbol,
    lengths: &ArrayLength,
    kind: Effect,
    name: &Symbol,
) -> Result<Stmt, LoweringError> {
    let arg = m.symbol("operand")?;
    let mut params = vec![];
    let mut body = vec![];
    match kind {
        Effect::Length => body.push(Stmt::return_(lengths.read(receiver))),
        Effect::Read => {
            // Core has already compared this literal to the full live length.
            // Only normalize the index here. Do not read length a second time.
            let index = m.numeric_index("index")?;
            let item = m.symbol("observed")?;
            body.push(Stmt::checked_index(&index, Expr::local(&arg), u32::MAX));
            body.push(Stmt::constant(&item, Expr::indexed_read(receiver, &index)));
            body.push(Stmt::check_rust_value(SchemaType::U32.predicate(&item)));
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
    let (list, guard) = SchemaType::vector_with_length(&mut m, &SchemaType::U32, &lengths)?;
    let mut decls = vec![length_guard, guard];
    let mut exports = vec![];
    for root in roots {
        let unit = root.core();
        // checked_index uses an exclusive u32 limit.
        if unit.profile() != profile || root.action() == Action::Read(u32::MAX) {
            return Err(LoweringError::UnsupportedSignature);
        }
        let entry = m.symbol("entry")?;
        let receiver = m.symbol("receiver")?;
        let mut params = vec![receiver.clone()];
        let mut args = vec![];
        let mut body = vec![Stmt::check_rust_value(list.predicate(&receiver))];
        if matches!(root.action(), Action::PushOwned | Action::PushBorrowed) {
            let value = m.symbol("word")?;
            body.push(Stmt::check_u32(&value));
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
            body.push(observation(&mut m, &receiver, &lengths, effect, &op)?);
            targets
                .entries
                .insert(i, host_imports::Target::WordVector(op, effect));
        }
        let kernel = scalar_into(
            &mut m,
            &unit.functions()[0],
            &mut body,
            None,
            ScalarTables {
                records: &[],
                enums: &[],
                record_objects: &[],
                copies: None,
                complete_unit: true,
                byte_reads: super::ByteReads::ReuseGuard,
                live_checks: &[],
                host_symbols: &targets,
            },
        )?;
        let result = Expr::call(Expr::local(&kernel), args);
        if root.action() == Action::PushOwned {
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
