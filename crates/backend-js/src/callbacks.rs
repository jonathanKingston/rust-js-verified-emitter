//! Checked host-to-Core event dispatch. Allocate the adapter once per
//! private target, including when several sites forward it. Only the host
//! supplies the live state and owns the per-application listener lifetime.
use crate::{
    host_imports::{Target, Targets},
    host_result,
};
use core_ir::{CompilationUnit, FunctionId, RecordId};
use js_tooling::{Binary, BuildError, Expr, ModuleBuilder, Stmt, Symbol};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(crate) struct Bindings {
    adapters: BTreeMap<usize, Symbol>,
    handles: BTreeMap<usize, Symbol>,
}

impl Bindings {
    pub(crate) fn bind(
        &mut self,
        m: &mut ModuleBuilder,
        decls: &mut Vec<Stmt>,
        unit: &CompilationUnit,
        target: FunctionId,
        handle: RecordId,
    ) -> Result<(Symbol, Symbol), BuildError> {
        if let std::collections::btree_map::Entry::Vacant(slot) = self.adapters.entry(target.0) {
            slot.insert(m.symbol("onEvent")?);
        }
        if let std::collections::btree_map::Entry::Vacant(slot) = self.handles.entry(handle.0) {
            let decode = m.symbol("eventHandle")?;
            let arg = m.symbol("handle")?;
            let mut body = vec![];
            let row = decode_row(m, unit, &mut body, &arg, handle)?;
            body.push(Stmt::return_(row));
            decls.push(Stmt::function(&decode, vec![arg], body));
            slot.insert(decode);
        }
        Ok((
            self.adapters[&target.0].clone(),
            self.handles[&handle.0].clone(),
        ))
    }
}

// Both boundary records have exactly one declared u32 field. Read it once
// after the shape check. Do not catch accessor exceptions or coerce numbers.
fn decode_row(
    m: &mut ModuleBuilder,
    unit: &CompilationUnit,
    body: &mut Vec<Stmt>,
    arg: &Symbol,
    record: RecordId,
) -> Result<Expr, BuildError> {
    let name = &unit.records()[record.0].fields[0].name;
    let key = host_result::one_key(m, arg, body)?;
    body.push(Stmt::check_rust_value(Expr::binary(
        Binary::Equal,
        key,
        Expr::string(name),
    )));
    let raw = m.symbol("raw")?;
    let field = m.admit_schema_field(name);
    body.push(Stmt::constant(&raw, Expr::schema_field_read(arg, &field)));
    body.push(Stmt::check_u32(&raw));
    Ok(Expr::record(vec![Expr::local(&raw)]))
}

pub(crate) fn link(
    m: &mut ModuleBuilder,
    decls: &mut Vec<Stmt>,
    unit: &CompilationUnit,
    targets: &Targets,
    entries: &[Symbol],
    schemas: &BTreeMap<usize, js_tooling::RecordSchema>,
) -> Result<(), crate::LoweringError> {
    let mut linked = BTreeSet::new();
    for binding in targets.entries.values() {
        let Target::RegisterEvent {
            handler,
            target,
            event,
            guard_event,
            ..
        } = binding
        else {
            continue;
        };
        if linked.insert(target.0) {
            let state = m.symbol("liveState")?;
            let arg = m.symbol("event")?;
            // Guard before touching the event. Keep the live identity and
            // re-read its fields later as required by the checked body.
            let state_guard = schemas
                .get(&target.0)
                .ok_or(crate::LoweringError::InvalidExternalTargets)?;
            let mut body = vec![Stmt::check_rust_value(state_guard.predicate(&state))];
            if *guard_event {
                let name = &unit.records()[event.0].fields[0].name;
                let schema = js_tooling::RecordSchema::new(vec![(
                    m.admit_schema_field(name),
                    js_tooling::SchemaType::U32,
                )])?;
                body.push(Stmt::check_rust_value(schema.predicate(&arg)));
            }
            let row = decode_row(m, unit, &mut body, &arg, *event)?;
            body.push(Stmt::return_(Expr::call(
                Expr::local(&entries[target.0]),
                vec![Expr::local(&state), row],
            )));
            decls.push(Stmt::function(handler, vec![state, arg], body));
        }
    }
    Ok(())
}
