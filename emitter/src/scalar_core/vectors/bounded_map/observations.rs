//! Bound private vector observations, direct append, and moves to one proven traversal.
//! Dense input provenance and the traversal bound still belong to the caller.
use super::*;
use crate::scalar_core::{RecordContext, wire_drop::Releases};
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
        let roles = check(source, declaration, &records.vectors, &records.owned_text)?;
        let original = &declaration.body["Structured"];
        let step = &original["body"]["statements"][roles.traversal.position]["kind"]["Loop"];
        let append = &step["statements"][roles.append.position]["kind"]["Call"];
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
            return Err(
                "private Vec observation requires allocation-only output element drop".into(),
            );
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
        Ok(Self {
            original: &declaration.body,
            roles,
        })
    }

    pub(crate) fn pointer_width(&self) -> core_ir::PointerWidth {
        self.roles.pointer_width
    }

    pub(crate) fn premise(&self) -> &Premise {
        &self.roles.premise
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

#[cfg(test)]
mod tests;
