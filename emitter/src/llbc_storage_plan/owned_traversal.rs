//! The argument of a private owned-vector traversal is never itself
//! forwarded. Account for every use of the original receiver, including
//! unwind blocks. The length/index, text and loop-owner checkers separately
//! certify the derived loans and every projected append before execution.
use super::*;
use crate::scalar_core::{RecordContext, local_place_occurrences, readonly_host_leaf};

/// Guarded public wire readers have the same receiver obligations as a
/// private traversal. They retain the wire length and index semantics.
pub(crate) fn check_guarded(
    source: &l::Source,
    decls: &BTreeMap<l::Id, &l::Declaration>,
    d: &l::Declaration,
    body: &l::StructuredBody,
    records: &RecordContext<'_>,
) -> Result<()> {
    let fields = FieldTypes::shared(records);
    let scope = split::Scope::for_body(
        body,
        &d.body,
        None,
        &records.wire_records,
        fields,
        None,
        &BTreeSet::new(),
    )?;
    let (params, result) = signature_with(d, fields)?;
    let [
        arg @ Shape::Reference {
            record,
            access: Access::Shared,
            ..
        },
    ] = params.as_slice()
    else {
        return Err("guarded traversal requires one shared receiver".into());
    };
    if body.locals.arg_count != 1
        || !records.wire_records.contains(record)
        || !scope
            .locals
            .get(&1)
            .is_some_and(|local| compatible(arg, local))
        || scope.locals.get(&0) != Some(&result)
        || !matches!(result, Shape::Record(_) | Shape::String)
    {
        return Err("guarded traversal requires its original receiver and owned result".into());
    }
    let types = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .map(|d| (d.def_id, d))
        .collect();
    let mut layouts = BTreeMap::new();
    collect_layout(*record, &types, &mut layouts, fields)?;
    check(&scope, &layouts, decls, d, records, source)
}

pub(super) fn check(
    scope: &split::Scope<'_>,
    layouts: &BTreeMap<l::Id, Vec<Shape>>,
    decls: &BTreeMap<l::Id, &l::Declaration>,
    decl: &l::Declaration,
    records: &RecordContext<'_>,
    source: &l::Source,
) -> Result<()> {
    let text = matches!(scope.locals.get(&0), Some(Shape::String));
    let mut proof = Receiver {
        scope,
        layouts,
        decls,
        records,
        copies: readonly_host_leaf::copy_u32(source)?,
        uses: 0,
        field: None,
        reads: 0,
        bool_copy: text
            .then(|| readonly_host_leaf::copy_bool(source))
            .transpose()?,
    };
    proof.walk(scope.statements, &decl.body["Structured"]["body"])?;
    if proof.uses != local_place_occurrences(&decl.body, 1) || proof.reads != 2 {
        return Err(
            "owned traversal requires only scalar reads and two direct shared vector loans".into(),
        );
    }
    Ok(())
}

struct Receiver<'a, 's> {
    scope: &'a split::Scope<'s>,
    layouts: &'a BTreeMap<l::Id, Vec<Shape>>,
    decls: &'a BTreeMap<l::Id, &'s l::Declaration>,
    records: &'a RecordContext<'s>,
    copies: Value,
    uses: usize,
    reads: usize,
    bool_copy: Option<Value>,
    field: Option<usize>,
}
impl Receiver<'_, '_> {
    fn walk(&mut self, rows: &[l::Statement], raw: &Value) -> Result<()> {
        const ERR: &str = "owned traversal requires a closed readonly receiver";
        let source = raw["statements"]
            .as_array()
            .filter(|original| original.len() == rows.len())
            .ok_or(ERR)?;
        for (row, original) in rows.iter().zip(source) {
            let kind = &original["kind"];
            match &row.kind {
                l::StatementKind::Loop(body) => self.walk(&body.statements, &kind["Loop"])?,
                l::StatementKind::Switch(branch) => {
                    for (i, arm) in branch.branches.iter().enumerate() {
                        self.walk(&arm.statements, &kind["Switch"]["branches"][i])?;
                    }
                }
                l::StatementKind::Assign(
                    target,
                    l::Rvalue::Use(l::Operand::Copy(input, _), mode),
                ) if reservation::root(input) == 1 => {
                    let read = place(input, self.scope, self.layouts)?;
                    if !read.dereference
                        || read.fields.len() != 1
                        || read.shape != Shape::U32
                        || !matches!(target.kind, l::PlaceKind::Local(_))
                        || mode != "Yes"
                        || kind["Assign"][1]["Use"][0]["Copy"][1] != self.copies
                    {
                        return Err(ERR.into());
                    }
                    self.uses += 1;
                }
                l::StatementKind::Assign(dest, l::Rvalue::Use(l::Operand::Copy(p, _), mode))
                    if self.bool_copy.is_some()
                        && matches!(p.kind, l::PlaceKind::Projection(..)) =>
                {
                    let copy = match self.scope.shape(p.ty.get())? {
                        Shape::U32 => &self.copies,
                        Shape::Bool => self.bool_copy.as_ref().ok_or(ERR)?,
                        _ => return Err(ERR.into()),
                    };
                    if mode != "Yes"
                        || !matches!(dest.kind, l::PlaceKind::Local(_))
                        || kind["Assign"][1]["Use"][0]["Copy"][1] != *copy
                    {
                        return Err(ERR.into());
                    }
                }
                l::StatementKind::Assign(_, l::Rvalue::Ref(borrow))
                    if reservation::root(&borrow.place) == 1 =>
                {
                    let read = place(&borrow.place, self.scope, self.layouts)?;
                    let [ordinal] = read.fields.as_slice() else {
                        return Err(ERR.into());
                    };
                    if !read.dereference
                        || !matches!(read.shape,Shape::Vector(inner) if matches!(*inner,Shape::Record(_)))
                        || self
                            .field
                            .replace(*ordinal)
                            .is_some_and(|old| old != *ordinal)
                    {
                        return Err(ERR.into());
                    }
                    crate::scalar_core::vectors::length::check_borrow(borrow, self.records)?;
                    self.uses += 1;
                    self.reads += 1;
                }
                l::StatementKind::Call(call) => {
                    let l::Function::Regular(target) = &call.call.func;
                    let l::FunctionKind::Fun(id) = target.kind;
                    let decl = self.decls.get(&id).ok_or(ERR)?;
                    if self.bool_copy.is_some()
                        && decl.item_meta.is_local
                        && !decl.item_meta.is_extern
                        && decl.src == "Normal"
                    {
                        // The source index/field checker and scoped string
                        // consumer validate the arguments. No record or loan
                        // is allowed across this private value-only edge.
                        let (inputs, output) = signature_with(decl, self.scope.field_types)?;
                        if matches!(inputs.as_slice(), [Shape::U32 | Shape::Str])
                            && output == Shape::String
                        {
                            continue;
                        }
                    }
                    if decl.item_meta.is_local
                        && (decl.item_meta.is_extern
                            || decl.src != "Normal"
                            || !call.call.args.is_empty()
                            || !matches!(signature_with(decl,self.scope.field_types)?,
                        (params, Shape::Record(_) | Shape::U32) if params.is_empty()))
                    {
                        return Err(ERR.into());
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}
