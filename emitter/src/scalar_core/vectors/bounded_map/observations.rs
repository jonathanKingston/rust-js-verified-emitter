//! Bound private vector observations, direct append, and moves to one proven traversal.
//! Dense input provenance and the traversal bound still belong to the caller.
use super::*;
use crate::scalar_core::{RecordContext, fieldless_enums, optional_drops, wire_drop::Releases};
use std::ptr;

pub(crate) struct Observations<'source> {
    original: &'source Value,
    roles: Witness,
}

#[derive(Default)]
pub(crate) struct Bound<'body> {
    pub(crate) vector_loans: BTreeSet<l::Id>,
    element_locals: BTreeSet<l::Id>,
    length: Option<&'body l::CallStatement>,
    index: Option<&'body l::CallStatement>,
    captures: Option<[&'body l::Borrow; 2]>,
    reborrow: Option<&'body l::Borrow>,
    pub(crate) append: Option<Append<'body>>,
    pub(crate) text_loan: Option<l::Id>,
    moves: Vec<&'body l::Operand>,
    pub(crate) quiet_calls: Vec<&'body l::CallStatement>,
    pub(crate) vacated_drops: Vec<&'body l::Statement>,
    pub(crate) input: Option<(l::Id, usize)>,
    pub(crate) owned_input: Option<(l::Id, usize)>,
    forward: Option<&'body l::Borrow>,
    pub(crate) conditional: Option<ConditionalSites<'body>>,
}

pub(crate) struct Append<'body> {
    pub(crate) reservation: &'body l::Statement,
    pub(crate) receiver: &'body l::Borrow,
    pub(crate) call: &'body l::CallStatement,
    pub(crate) loan: l::Id,
}

impl<'source> Observations<'source> {
    pub(crate) fn certify(
        source: &'source l::Source,
        declaration: &'source l::Declaration,
        records: &RecordContext<'source>,
    ) -> Result<Self> {
        let roles = checked_traversal_source(source, declaration, records)?;
        Ok(Self {
            original: &declaration.body,
            roles,
        })
    }

    pub(crate) fn pointer_width(&self) -> core_ir::PointerWidth {
        self.roles.pointer_width
    }

    pub(crate) fn premise(&self) -> Premise {
        let (input_parameter, input_field) = self.roles.input;
        Premise {
            input_parameter,
            input_field,
            maximum_length: core_ir::VECTOR_APPEND_MAX_LENGTH,
        }
    }

    /// Use the typed decode of the same original body supplied as `raw`.
    pub(crate) fn bind<'body>(
        &self,
        body: &'body l::StructuredBody,
        raw: &Value,
    ) -> Result<Bound<'body>> {
        if !ptr::eq(self.original, raw) {
            return Err("private Vec observation requires its original checked body".into());
        }
        let Some(l::Statement {
            kind: l::StatementKind::Loop(block),
        }) = body.body.statements.get(self.roles.traversal.position)
        else {
            return Err(SHAPE.into());
        };
        let call = |site: Site| -> Result<&l::CallStatement> {
            match block.statements.get(site.position).map(|s| &s.kind) {
                Some(l::StatementKind::Call(call)) => Ok(call),
                _ => Err(SHAPE.into()),
            }
        };
        let borrow = |position: usize| -> Result<(&l::Place, &l::Borrow)> {
            match block.statements.get(position).map(|s| &s.kind) {
                Some(l::StatementKind::Assign(destination, l::Rvalue::Ref(borrow))) => {
                    Ok((destination, borrow))
                }
                _ => Err(SHAPE.into()),
            }
        };
        let local = |place: &l::Place| -> Result<l::Id> {
            match place.kind {
                l::PlaceKind::Local(id) => Ok(id),
                _ => Err(FLOW.into()),
            }
        };
        let loan = |call: &l::CallStatement| match call.call.args.first() {
            Some(l::Operand::Move(place)) => local(place),
            _ => Err(FLOW.into()),
        };
        let length = call(self.roles.length)?;
        let index = call(self.roles.index)?;
        let len_loan = loan(length)?;
        let index_loan = loan(index)?;
        let (len_dest, len_borrow) = borrow(self.roles.length_loan.position)?;
        let (index_dest, index_borrow) = borrow(self.roles.index_loan.position)?;
        let (alias, reborrow) = borrow(self.roles.element_loan.position)?;
        if local(len_dest)? != len_loan || local(index_dest)? != index_loan {
            return Err(FLOW.into());
        }
        let root = &body.body.statements;
        let steps = &block.statements;
        let statement = |rows: &'body [l::Statement], site: Site| {
            rows.get(site.position).ok_or_else(|| SHAPE.to_owned())
        };
        let (reservation_dest, reservation_borrow) = borrow(self.roles.reservation.position)?;
        let append = call(self.roles.append)?;
        let reservation_local = local(reservation_dest)?;
        if loan(append)? != reservation_local
            || local(&reservation_borrow.place)? != self.roles.output
        {
            return Err(FLOW.into());
        }
        let version = match &statement(root, self.roles.snapshot_version)?.kind {
            l::StatementKind::Call(call) => call,
            _ => return Err(SHAPE.into()),
        };
        let source_move = |statement: &'body l::Statement| -> Result<&'body l::Operand> {
            match &statement.kind {
                l::StatementKind::Assign(_, l::Rvalue::Use(output @ l::Operand::Move(_), _)) => {
                    Ok(output)
                }
                _ => Err(FLOW.into()),
            }
        };
        let moved_field = |statement: &'body l::Statement| -> Result<&'body l::Operand> {
            match &statement.kind {
                l::StatementKind::Assign(_, l::Rvalue::Aggregate(_, fields)) => {
                    match fields.last() {
                        Some(operand @ l::Operand::Move(_)) => Ok(operand),
                        _ => Err(FLOW.into()),
                    }
                }
                _ => Err(FLOW.into()),
            }
        };
        let vacated_drops = vec![
            statement(steps, self.roles.drop_title)?,
            statement(root, self.roles.drop_moved)?,
            statement(root, self.roles.drop_output)?,
        ];
        if !vacated_drops
            .iter()
            .all(|site| matches!(site.kind, l::StatementKind::Drop { .. }))
        {
            return Err(SHAPE.into());
        }
        Ok(Bound {
            vector_loans: BTreeSet::from([len_loan, index_loan]),
            element_locals: BTreeSet::from([local(&index.dest)?, local(alias)?]),
            length: Some(length),
            index: Some(index),
            captures: Some([len_borrow, index_borrow]),
            reborrow: Some(reborrow),
            append: Some(Append {
                reservation: statement(steps, self.roles.reservation)?,
                receiver: reservation_borrow,
                call: append,
                loan: reservation_local,
            }),
            text_loan: Some(local(borrow(self.roles.title_loan.position)?.0)?),
            conditional: None,
            moves: vec![
                moved_field(statement(steps, self.roles.row)?)?,
                source_move(statement(root, self.roles.terminal_move)?)?,
                moved_field(statement(root, self.roles.result)?)?,
            ],
            quiet_calls: vec![
                length,
                index,
                call(self.roles.title_view)?,
                call(self.roles.title_copy)?,
                append,
                version,
            ],
            vacated_drops,
            input: Some((self.premise().input_parameter, self.premise().input_field)),
            owned_input: None,
            forward: None,
        })
    }
}

impl<'body> Bound<'body> {
    pub(in crate::scalar_core::vectors) fn owned_projection(
        sites: super::super::private_observation::Binding<'body>,
    ) -> Self {
        Self {
            owned_input: Some(sites.input),
            vector_loans: BTreeSet::from(sites.vectors),
            element_locals: BTreeSet::from(sites.elements),
            captures: Some(sites.captures),
            reborrow: Some(sites.view),
            forward: Some(sites.forward),
            length: Some(sites.length),
            index: Some(sites.index),
            quiet_calls: vec![sites.length, sites.index, sites.consumer],
            ..Self::default()
        }
    }

    pub(crate) fn forwards(&self, borrow: &l::Borrow) -> bool {
        self.forward
            .is_some_and(|original| ptr::eq(original, borrow))
    }

    pub(crate) fn length(&self, call: &l::CallStatement) -> bool {
        self.length.is_some_and(|original| ptr::eq(original, call))
    }

    pub(crate) fn index(&self, call: &l::CallStatement) -> bool {
        self.index.is_some_and(|original| ptr::eq(original, call))
    }

    pub(crate) fn capture(&self, borrow: &l::Borrow) -> bool {
        self.captures
            .is_some_and(|sites| sites.into_iter().any(|original| ptr::eq(original, borrow)))
    }

    pub(crate) fn reborrow(&self, borrow: &l::Borrow) -> bool {
        self.reborrow
            .is_some_and(|original| ptr::eq(original, borrow))
            || self
                .conditional
                .as_ref()
                .is_some_and(|sites| ptr::eq(sites.clone_loan, borrow))
    }

    /// An independently checked direct output append is outside this read plan.
    /// The reservation remains subject to ordinary append admission and lowering.
    pub(crate) fn output_reservation(&self, borrow: &l::Borrow) -> bool {
        self.append
            .as_ref()
            .is_some_and(|site| ptr::eq(site.receiver, borrow))
    }

    pub(crate) fn transfers(&self, operand: &l::Operand) -> bool {
        self.moves
            .iter()
            .any(|&original| ptr::eq(original, operand))
    }

    pub(crate) fn vacated_drop(&self, statement: &l::Statement) -> bool {
        self.vacated_drops
            .iter()
            .any(|&original| ptr::eq(original, statement))
    }

    pub(crate) fn element(&self, id: l::Id) -> bool {
        self.element_locals.contains(&id)
    }
}

pub(super) fn is_original_declaration(source: &l::Source, declaration: &l::Declaration) -> bool {
    let mut candidates = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|candidate| candidate.def_id == declaration.def_id);
    candidates
        .next()
        .is_some_and(|original| ptr::eq(original, declaration))
        && candidates.next().is_none()
}

/// Resolve exact library and cleanup authorities from this same source.
pub(super) fn source_authorities(source: &l::Source) -> Result<RecordContext<'_>> {
    let option = l::option_schema::identify(source)?;
    Ok(RecordContext {
        vectors: Intrinsics::identify(source)?,
        owned_text: owned_text::Intrinsics::identify(source)?,
        enums: fieldless_enums::Enums::identify(source),
        option_drops: optional_drops::Intrinsics::identify(source, option)?,
        option_declaration: source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|ty| Some(ty.def_id) == option),
        ..RecordContext::default()
    })
}

/// The shared source check discharges all original output releases. Target
/// storage and the behavior of later observations belong to each caller.
pub(super) fn checked_traversal_source(
    source: &l::Source,
    declaration: &l::Declaration,
    records: &RecordContext<'_>,
) -> Result<Witness> {
    let roles = check(source, declaration, &records.vectors, &records.owned_text)?;
    let original = &declaration.body["Structured"];
    let step = &original["body"]["statements"][roles.traversal.position]["kind"]["Loop"];
    let append = &step["statements"][roles.append.position]["kind"]["Call"];
    checked_output_release(source, records, original, append)?;
    Ok(roles)
}

fn checked_output_release(
    source: &l::Source,
    records: &RecordContext<'_>,
    original: &Value,
    append: &Value,
) -> Result<()> {
    let element_drop = &append["on_unwind"]["statements"][0]["kind"]["Drop"];
    let vector_drop = &append["on_unwind"]["statements"][1]["kind"]["Drop"];
    let element = parsed_type(&element_drop["place"]["ty"])?;
    let l::Type::Adt(element) = element.get() else {
        return Err("private Vec observation requires a nominal output element".into());
    };
    let count = original["bound_body_regions"].as_u64().ok_or(SHAPE)?;
    let releases = Releases::identify_records(source, records, &BTreeSet::from([element.id]));
    if !releases.accepts(
        element,
        &element_drop["fn_ptr"],
        &element_drop["kind"],
        count,
    )? {
        return Err("private Vec observation requires allocation-only output element drop".into());
    }
    // The source witness ties both earlier edges to this same owned local,
    // exact canonical Vec glue and nested storage-end/terminate order.
    // The standard Vec implementation must stay opaque; the only invoked
    // element glue is the generated, allocation-only product above.
    let vector_glue = id(&vector_drop["fn_ptr"]["kind"]["Fun"])?;
    let mut declarations = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|d| d.def_id == vector_glue);
    if !matches!(declarations.next(), Some(d) if d.body == "Opaque")
        || declarations.next().is_some()
    {
        return Err("private Vec observation requires opaque standard Vec drop glue".into());
    }
    Ok(())
}

pub(super) fn checked_conditional_source(
    source: &l::Source,
    declaration: &l::Declaration,
    records: &RecordContext<'_>,
) -> Result<conditional_map::Conditional> {
    let roles = conditional_map::check(
        source,
        declaration,
        &records.vectors,
        &records.owned_text,
        &mut crate::scalar_core::fieldless_enums::Enums::identify(source),
    )?;
    let original = &declaration.body["Structured"];
    let steps =
        &original["body"]["statements"][roles.traversal.position]["kind"]["Loop"]["statements"];
    let append = &steps[roles.selection_switch.position]["kind"]["Switch"]["branches"][0]["statements"]
        [roles.append.position]["kind"]["Call"];
    checked_output_release(source, records, original, append)?;
    Ok(roles)
}

// A separate enrollment path keeps the unconditional snapshot inventory
// and projected/wire overloads independent of this traversal.
pub(crate) struct ConditionalObservation<'source> {
    original: &'source Value,
    pub(crate) roles: conditional_map::Conditional,
}

pub(crate) struct ConditionalSites<'body> {
    pub(crate) mention: &'body l::Statement,
    pub(crate) switch: &'body l::Switch,
    pub(crate) clone_call: &'body l::CallStatement,
    clone_loan: &'body l::Borrow,
    pub(crate) cases: Vec<(u32, usize)>,
}

impl<'source> ConditionalObservation<'source> {
    pub(crate) fn certify(
        source: &'source l::Source,
        declaration: &'source l::Declaration,
        records: &RecordContext<'source>,
    ) -> Result<Self> {
        let roles = checked_conditional_source(source, declaration, records)?;
        Ok(Self {
            original: &declaration.body,
            roles,
        })
    }

    pub(crate) fn pointer_width(&self) -> core_ir::PointerWidth {
        self.roles.pointer_width
    }

    pub(crate) fn bind<'body>(
        &self,
        body: &'body l::StructuredBody,
        raw: &Value,
    ) -> Result<Bound<'body>> {
        if !ptr::eq(self.original, raw) {
            return Err("conditional Vec producer requires its original checked body".into());
        }
        let roles = &self.roles;
        let root = &body.body;
        let l::StatementKind::Loop(steps) = &statement(root, roles.traversal)?.kind else {
            return Err(SHAPE.into());
        };
        let l::StatementKind::Switch(selection) = &statement(steps, roles.selection_switch)?.kind
        else {
            return Err(SHAPE.into());
        };
        let l::StatementKind::Switch(switch) = &statement(steps, roles.enum_switch)?.kind else {
            return Err(SHAPE.into());
        };
        let selected = selection.branches.first().ok_or(SHAPE)?;
        let length = orig_call(steps, roles.length)?;
        let index = orig_call(steps, roles.index)?;
        let clone_call = orig_call(selected, roles.clone_call)?;
        let append = orig_call(selected, roles.append)?;
        let ((len_dest, len_borrow), (index_dest, index_borrow)) = (
            orig_borrow(steps, roles.length_loan)?,
            orig_borrow(steps, roles.index_loan)?,
        );
        let (alias, reborrow) = orig_borrow(steps, roles.element_loan)?;
        let (res_dest, res_borrow) = orig_borrow(selected, roles.reservation)?;
        let (clone_dest, clone_loan) = orig_borrow(selected, roles.clone_loan)?;
        let terminal = statement(root, roles.terminal_move)?;
        let l::StatementKind::Assign(_, l::Rvalue::Use(output @ l::Operand::Move(_), _)) =
            &terminal.kind
        else {
            return Err(FLOW.into());
        };
        let l::StatementKind::Assign(_, l::Rvalue::Aggregate(_, fields)) =
            &statement(root, roles.result)?.kind
        else {
            return Err(FLOW.into());
        };
        let moved = fields.first().ok_or(FLOW)?;
        Ok(Bound {
            vector_loans: BTreeSet::from([typed_local(len_dest)?, typed_local(index_dest)?]),
            element_locals: BTreeSet::from([
                typed_local(&index.dest)?,
                typed_local(alias)?,
                typed_local(clone_dest)?,
            ]),
            length: Some(length),
            index: Some(index),
            captures: Some([len_borrow, index_borrow]),
            reborrow: Some(reborrow),
            append: Some(Append {
                reservation: statement(selected, roles.reservation)?,
                receiver: res_borrow,
                call: append,
                loan: typed_local(res_dest)?,
            }),
            moves: vec![output, moved],
            quiet_calls: vec![
                orig_call(root, roles.initializer)?,
                length,
                index,
                clone_call,
                append,
            ],
            vacated_drops: vec![
                statement(root, roles.drop_moved)?,
                statement(root, roles.drop_output)?,
            ],
            input: Some(roles.input),
            conditional: Some(ConditionalSites {
                mention: statement(steps, roles.enum_mention)?,
                switch,
                clone_call,
                clone_loan,
                cases: roles
                    .cases
                    .iter()
                    .map(|case| (case.tag, case.branch))
                    .collect(),
            }),
            ..Bound::default()
        })
    }
}

fn statement(block: &l::Block, site: Site) -> Result<&l::Statement> {
    block
        .statements
        .get(site.position)
        .ok_or_else(|| SHAPE.into())
}

fn orig_call(block: &l::Block, site: Site) -> Result<&l::CallStatement> {
    match &statement(block, site)?.kind {
        l::StatementKind::Call(call) => Ok(call),
        _ => Err(SHAPE.into()),
    }
}

fn orig_borrow(block: &l::Block, site: Site) -> Result<(&l::Place, &l::Borrow)> {
    match &statement(block, site)?.kind {
        l::StatementKind::Assign(dest, l::Rvalue::Ref(borrow)) => Ok((dest, borrow)),
        _ => Err(SHAPE.into()),
    }
}

fn typed_local(place: &l::Place) -> Result<l::Id> {
    match place.kind {
        l::PlaceKind::Local(id) => Ok(id),
        _ => Err(FLOW.into()),
    }
}

#[cfg(test)]
mod tests;
