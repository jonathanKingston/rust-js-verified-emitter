//! Structural plans and a narrower admission policy for private flat-record loans.
//! The public analyze API alone never authorizes executable lowering.
//! Region identities are retained, never interpreted as a lifetime certificate.
use crate::llbc as l;
mod owner_liveness;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
type Result<T> = std::result::Result<T, String>;
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RegionIdentity {
    Body(l::Id),
    Free(l::Id),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    Shared,
    Writable,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Shape {
    Unit,
    Bool,
    U32,
    Record(l::Id),
    Reference {
        region: RegionIdentity,
        record: l::Id,
        access: Access,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlatPlace {
    pub local: l::Id,
    pub dereference: bool,
    pub field: Option<usize>,
    pub shape: Shape,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BorrowSite {
    /// Zero-based position in this function's top-level statement sequence.
    pub statement: usize,
    pub destination: l::Id,
    pub place: FlatPlace,
    pub two_phase: bool,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionPlan {
    pub declaration: l::Id,
    pub parameters: Vec<Shape>,
    pub result: Shape,
    pub storage_locals: BTreeSet<l::Id>,
    pub borrows: Vec<BorrowSite>,
    pub callees: BTreeSet<l::Id>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoragePlan {
    pub functions: Vec<FunctionPlan>,
}
fn empty_except_regions(g: &l::Generics) -> Result<()> {
    if g.iter().any(|(k, v)| k != "regions" && !v.is_empty()) {
        return Err("storage plan refuses non-region generics".into());
    }
    Ok(())
}
fn region(v: &Value) -> Result<RegionIdentity> {
    if let Some(id) = v.get("Body").and_then(Value::as_u64)
        && v.as_object().is_some_and(|o| o.len() == 1)
    {
        return Ok(RegionIdentity::Body(
            id.try_into().map_err(|_| "region overflow")?,
        ));
    }
    if let Some(free) = v
        .get("Var")
        .and_then(|v| v.get("Free"))
        .and_then(Value::as_u64)
        && v.as_object().is_some_and(|o| o.len() == 1)
        && v["Var"].as_object().is_some_and(|o| o.len() == 1)
    {
        return Ok(RegionIdentity::Free(
            free.try_into().map_err(|_| "region overflow")?,
        ));
    }
    Err("storage plan requires explicit supported region identity".into())
}
fn shape(t: &l::Type) -> Result<Shape> {
    Ok(match t {
        l::Type::Scalar(l::Scalar::Bool) => Shape::Bool,
        l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(w))) if w == "U32" => {
            Shape::U32
        }
        l::Type::Adt(a) if a.generics.values().all(Vec::is_empty) => {
            if a.builtin.as_deref() == Some("Tuple") {
                Shape::Unit
            } else if a.builtin.is_none() {
                Shape::Record(a.id)
            } else {
                return Err("unsupported storage-plan builtin".into());
            }
        }
        l::Type::Ref(r, t, a) => {
            let Shape::Record(record) = shape(t.get())? else {
                return Err("storage plan refuses scalar-cell or nested references".into());
            };
            Shape::Reference {
                region: region(r)?,
                record,
                access: match a {
                    l::Mutability::Shared => Access::Shared,
                    l::Mutability::Mut => Access::Writable,
                },
            }
        }
        _ => return Err("storage plan requires u32/bool/unit or flat records".into()),
    })
}
fn compatible(a: &Shape, b: &Shape) -> bool {
    match (a, b) {
        (
            Shape::Reference {
                record: a,
                access: x,
                ..
            },
            Shape::Reference {
                record: b,
                access: y,
                ..
            },
        ) => a == b && x == y,
        _ => a == b,
    }
}
#[derive(serde::Deserialize)]
enum PointerMetadata {
    Const(l::Untagged<MetadataConstant>),
}
#[derive(serde::Deserialize)]
struct MetadataConstant {
    ty: l::Untagged<l::Type>,
    kind: UnitConstant,
}
#[derive(serde::Deserialize)]
enum UnitConstant {
    Adt(Option<l::Id>, Vec<Value>),
}
/// Decode only the retained metadata field; types use the shared LLBC model.
pub fn validate_unit_metadata(borrow: &l::Borrow) -> Result<()> {
    let o: PointerMetadata = serde_json::from_value(borrow.ptr_metadata.clone())
        .map_err(|_| "borrow requires explicit unit pointer metadata")?;
    let PointerMetadata::Const(c) = o;
    let c = c.get();
    if !matches!(shape(c.ty.get())?, Shape::Unit)
        || !matches!(&c.kind,UnitConstant::Adt(None,fields) if fields.is_empty())
    {
        return Err("borrow metadata must be the exact unit constant".into());
    }
    Ok(())
}
fn place(
    p: &l::Place,
    locals: &BTreeMap<l::Id, Shape>,
    layouts: &BTreeMap<l::Id, Vec<Shape>>,
) -> Result<FlatPlace> {
    let expected = shape(p.ty.get())?;
    let mut found = match &p.kind {
        l::PlaceKind::Local(id) => FlatPlace {
            local: *id,
            dereference: false,
            field: None,
            shape: locals
                .get(id)
                .cloned()
                .ok_or("unknown storage-plan local")?,
        },
        l::PlaceKind::Projection(base, l::Projection::Deref) => {
            let mut q = place(base, locals, layouts)?;
            if q.dereference || q.field.is_some() {
                return Err("storage plan refuses nested dereference".into());
            }
            let Shape::Reference { record, .. } = q.shape else {
                return Err("deref requires a record reference".into());
            };
            q.dereference = true;
            q.shape = Shape::Record(record);
            q
        }
        l::PlaceKind::Projection(base, l::Projection::Field(None, index)) => {
            let mut q = place(base, locals, layouts)?;
            if q.field.is_some() {
                return Err("storage plan refuses nested fields".into());
            }
            let Shape::Record(id) = q.shape else {
                return Err("field requires a record".into());
            };
            q.shape = layouts
                .get(&id)
                .and_then(|f| f.get(*index))
                .cloned()
                .ok_or("unknown nominal field")?;
            q.field = Some(*index);
            q
        }
        _ => return Err("unsupported storage-plan projection".into()),
    };
    if found.shape != expected {
        return Err("storage-plan place annotation mismatch".into());
    }
    found.shape = expected;
    Ok(found)
}
fn operand(
    o: &l::Operand,
    locals: &BTreeMap<l::Id, Shape>,
    layouts: &BTreeMap<l::Id, Vec<Shape>>,
    initialized: &BTreeSet<l::Id>,
) -> Result<Shape> {
    match o {
        l::Operand::Copy(p, _) | l::Operand::Move(p) => {
            let q = place(p, locals, layouts)?;
            if !initialized.contains(&q.local) {
                return Err("read of uninitialized/dead/moved local".into());
            }
            let s = q.shape;
            if matches!(s, Shape::Record(_)) {
                return Err("storage plan refuses whole-record moves or copies".into());
            }
            if matches!(o, l::Operand::Copy(..)) && matches!(s, Shape::Reference { .. }) {
                return Err("storage plan requires explicit reference moves".into());
            }
            Ok(s)
        }
        l::Operand::Const(c) => match (&c.get().kind, shape(c.get().ty.get())?) {
            (l::ConstantKind::Bool(_), Shape::Bool) => Ok(Shape::Bool),
            (l::ConstantKind::Integer(l::IntegerConstant::Unsigned(w, n)), Shape::U32)
                if w == "U32" && n.parse::<u32>().is_ok() =>
            {
                Ok(Shape::U32)
            }
            _ => Err("unsupported storage-plan constant".into()),
        },
    }
}
fn signature(d: &l::Declaration) -> Result<(Vec<Shape>, Shape)> {
    empty_except_regions(&d.generics)?;
    let s: l::Signature =
        serde_json::from_value(d.signature.clone()).map_err(|e| format!("signature: {e}"))?;
    if s.is_unsafe != Value::Bool(false) || s.abi != Value::String("Rust".into()) || s.is_variadic {
        return Err("storage plan requires explicit safe Rust ABI".into());
    }
    Ok((
        s.inputs
            .iter()
            .map(|t| shape(t.get()))
            .collect::<Result<_>>()?,
        shape(s.output.get())?,
    ))
}
/// Structural planning only; shared lowering additionally requires the stricter policy.
/// Success is structural readiness, not borrow checking or translation validity.
pub fn analyze(source: &l::Source, roots: &[l::Id]) -> Result<StoragePlan> {
    if source.has_errors
        || source.charon_version != "0.1.336"
        || source.translated.preset != "Aeneas"
    {
        return Err("unexpected LLBC source metadata".into());
    }
    source.translated.pointer_width()?;
    if roots.is_empty() || roots.iter().collect::<BTreeSet<_>>().len() != roots.len() {
        return Err("empty or duplicate storage-plan roots".into());
    }
    let mut decls = BTreeMap::new();
    for d in source.translated.fun_decls.iter().flatten() {
        if decls.insert(d.def_id, d).is_some() {
            return Err("duplicate declaration identity".into());
        }
    }
    let mut types = BTreeMap::new();
    for d in source.translated.type_decls.iter().flatten() {
        if types.insert(d.def_id, d).is_some() {
            return Err("duplicate type identity".into());
        }
    }
    let mut layouts = BTreeMap::new();
    // Decode only reachable record layouts later, retaining unrelated source types.
    let mut queue = roots.to_vec();
    let mut plans = vec![];
    let mut visited = BTreeSet::new();
    while let Some(id) = queue.pop() {
        if !visited.insert(id) {
            continue;
        }
        if visited.len() > 256 {
            return Err("storage-plan declaration budget".into());
        }
        let d = *decls.get(&id).ok_or("missing private callee")?;
        if !d.item_meta.is_local || d.item_meta.is_extern {
            return Err("storage plan requires local definitions".into());
        }
        let (parameters, result) = signature(d)?;
        if matches!(result, Shape::Reference { .. })
            || roots.contains(&id)
                && parameters
                    .iter()
                    .any(|t| matches!(t, Shape::Reference { .. }))
        {
            return Err("storage plan refuses public or returned references".into());
        }
        if d.src != "Normal" {
            let self_ty = d
                .src
                .get("InherentImpl")
                .and_then(|x| x.get("self_ty"))
                .ok_or("unsupported callable source kind")?;
            let self_ty: l::Untagged<l::Type> =
                serde_json::from_value(self_ty.clone()).map_err(|_| "bad inherent Self type")?;
            let Shape::Record(self_id) = shape(self_ty.get())? else {
                return Err("inherent Self must be record".into());
            };
            if !matches!(parameters.first(),Some(Shape::Reference{record,..}) if *record==self_id) {
                return Err("inherent receiver/Self mismatch".into());
            }
        }
        let l::Body::Structured(body) =
            serde_json::from_value(d.body.clone()).map_err(|e| format!("body: {e}"))?
        else {
            return Err("requires structured body".into());
        };
        let mut locals = BTreeMap::new();
        for local in &body.locals.locals {
            if locals.insert(local.index, shape(local.ty.get())?).is_some() {
                return Err("duplicate local".into());
            }
        }
        if body.locals.arg_count != parameters.len()
            || locals.get(&0) != Some(&result)
            || parameters
                .iter()
                .enumerate()
                .any(|(i, t)| !compatible(t, locals.get(&(i + 1)).unwrap_or(&Shape::Unit)))
        {
            return Err("signature/local mismatch".into());
        }
        for s in locals.values() {
            let record = match s {
                Shape::Record(id) | Shape::Reference { record: id, .. } => Some(*id),
                _ => None,
            };
            if let Some(id) = record
                && let std::collections::btree_map::Entry::Vacant(e) = layouts.entry(id)
            {
                let t = *types.get(&id).ok_or("unknown record declaration")?;
                if !t.item_meta.is_local
                    || t.item_meta.is_extern
                    || t.generics.values().any(|v| !v.is_empty())
                {
                    return Err("requires local nongeneric flat record".into());
                }
                let l::RecordKind::Struct(fields) =
                    serde_json::from_value(t.kind.clone()).map_err(|_| "requires struct")?;
                let fields = fields
                    .iter()
                    .map(|f| shape(f.ty.get()))
                    .collect::<Result<Vec<_>>>()?;
                if fields
                    .iter()
                    .any(|t| !matches!(t, Shape::U32 | Shape::Bool))
                {
                    return Err("storage plan refuses nested or unsupported fields".into());
                }
                e.insert(fields);
            }
        }
        let mut plan = FunctionPlan {
            declaration: id,
            parameters,
            result,
            storage_locals: BTreeSet::new(),
            borrows: vec![],
            callees: BTreeSet::new(),
        };
        if body
            .body
            .statements
            .iter()
            .any(|s| matches!(s.kind, l::StatementKind::Switch(_)))
            && locals
                .values()
                .all(|t| matches!(t, Shape::U32 | Shape::Bool | Shape::Unit))
        {
            crate::scalar_core::lower(d).map_err(|e| format!("scalar dependency: {e}"))?;
        } else {
            inspect(&body.body, &locals, &layouts, &decls, &mut plan)?;
        }
        queue.extend(plan.callees.iter().copied());
        plans.push(plan);
    }
    plans.sort_by_key(|p| p.declaration);
    Ok(StoragePlan { functions: plans })
}
fn inspect(
    block: &l::Block,
    locals: &BTreeMap<l::Id, Shape>,
    layouts: &BTreeMap<l::Id, Vec<Shape>>,
    decls: &BTreeMap<l::Id, &l::Declaration>,
    plan: &mut FunctionPlan,
) -> Result<()> {
    let mut initialized: BTreeSet<_> = (1..=plan.parameters.len()).collect();
    let mut references: BTreeMap<l::Id, FlatPlace> = BTreeMap::new();
    let mut pending = None;
    let mut returned = false;
    for (position, s) in block.statements.iter().enumerate() {
        if returned {
            return Err("statement after return".into());
        }
        match &s.kind {
            l::StatementKind::StorageLive(id) => {
                if pending.is_some() && !matches!(locals.get(id), Some(Shape::U32 | Shape::Bool)) {
                    return Err("non-scalar storage change during reservation".into());
                }
                if !locals.contains_key(id) {
                    return Err("unknown storage local".into());
                }
                initialized.remove(id);
                references.remove(id);
            }
            l::StatementKind::StorageDead(id) => {
                if !locals.contains_key(id) {
                    return Err("unknown storage local".into());
                }
                if pending.is_some() && !matches!(locals.get(id), Some(Shape::U32 | Shape::Bool)) {
                    return Err("two-phase borrow died before call".into());
                }
                initialized.remove(id);
                references.remove(id);
            }
            l::StatementKind::Borrowck(l::Borrowck::FakeRead(p)) => {
                let q = place(p, locals, layouts)?;
                if !initialized.contains(&q.local) {
                    return Err("fake read of uninitialized local".into());
                }
                if pending.is_some()
                    && (q.dereference
                        || q.field.is_some()
                        || !matches!(q.shape, Shape::Bool | Shape::U32))
                {
                    return Err("non-inert fake read during reservation".into());
                }
            }
            l::StatementKind::Assign(dest, l::Rvalue::Ref(b)) => {
                if pending.is_some() {
                    return Err("competing borrow during two-phase reservation".into());
                }
                validate_unit_metadata(b)?;
                let dst = place(dest, locals, layouts)?;
                let src = place(&b.place, locals, layouts)?;
                if dst.dereference || dst.field.is_some() || src.field.is_some() {
                    return Err("requires whole flat record borrow/local destination".into());
                }
                let Shape::Reference { record, access, .. } = dst.shape else {
                    return Err("borrow destination must be reference".into());
                };
                if src.shape != Shape::Record(record) {
                    return Err("borrow pointee mismatch".into());
                }
                let two_phase = matches!(b.kind, l::BorrowKind::TwoPhaseMut);
                match b.kind {
                    l::BorrowKind::Shared if access == Access::Shared => {}
                    l::BorrowKind::Mut | l::BorrowKind::TwoPhaseMut
                        if access == Access::Writable => {}
                    _ => return Err("borrow kind/access mismatch".into()),
                }
                if src.dereference {
                    let Some(Shape::Reference { access: source, .. }) = locals.get(&src.local)
                    else {
                        return Err("bad reference origin".into());
                    };
                    if access == Access::Writable && *source != Access::Writable {
                        return Err("cannot upgrade shared borrow".into());
                    }
                    if !initialized.contains(&src.local) {
                        return Err("reborrow requires initialized reference".into());
                    }
                } else {
                    if src.local == 0
                        || src.local <= plan.parameters.len()
                        || !initialized.contains(&src.local)
                    {
                        return Err("borrow requires initialized owned local".into());
                    }
                    plan.storage_locals.insert(src.local);
                }
                if two_phase {
                    pending = Some(dst.local);
                }
                references.insert(dst.local, src.clone());
                initialized.insert(dst.local);
                plan.borrows.push(BorrowSite {
                    statement: position,
                    destination: dst.local,
                    place: src,
                    two_phase,
                });
            }
            l::StatementKind::Assign(dest, r) => {
                let dst = place(dest, locals, layouts)?;
                if (dst.dereference || dst.field.is_some()) && !initialized.contains(&dst.local) {
                    return Err("write through uninitialized/dead/moved base".into());
                }
                if matches!(dst.shape, Shape::Reference { .. }) {
                    return Err("reference assignment requires explicit borrow".into());
                }
                if pending.is_some()
                    && (dst.dereference
                        || dst.field.is_some()
                        || !matches!(r, l::Rvalue::Use(..))
                        || !matches!(dst.shape, Shape::Bool | Shape::U32))
                {
                    return Err("effect during two-phase reservation".into());
                }
                if pending.is_some() {
                    let l::Rvalue::Use(o, _) = r else {
                        return Err("reservation allows only scalar Use".into());
                    };
                    if let l::Operand::Move(p) | l::Operand::Copy(p, _) = o
                        && !matches!(p.kind, l::PlaceKind::Local(_))
                    {
                        return Err(
                            "reservation allows only local/constant scalar preparation".into()
                        );
                    }
                }
                let actual = match r {
                    l::Rvalue::Use(o, _) => operand(o, locals, layouts, &initialized)?,
                    l::Rvalue::BinaryOp(op, a, b) => {
                        let a = operand(a, locals, layouts, &initialized)?;
                        let b = operand(b, locals, layouts, &initialized)?;
                        if a != b || !matches!(a, Shape::U32 | Shape::Bool) {
                            return Err("binary operand mismatch".into());
                        }
                        match op {
                            l::BinaryOp::Eq | l::BinaryOp::Ne => Shape::Bool,
                            l::BinaryOp::Lt | l::BinaryOp::Gt if a == Shape::U32 => Shape::Bool,
                            l::BinaryOp::Add(l::Overflow::Panic)
                            | l::BinaryOp::Sub(l::Overflow::Panic)
                                if a == Shape::U32 =>
                            {
                                Shape::U32
                            }
                            _ => return Err("unsupported planned binary operation".into()),
                        }
                    }
                    l::Rvalue::Aggregate(l::Aggregate::Adt(a, None, None), args) => {
                        if pending.is_some()
                            || dst.dereference
                            || dst.field.is_some()
                            || plan.storage_locals.contains(&dst.local)
                        {
                            return Err(
                                "record replacement after borrow or during reservation".into()
                            );
                        }
                        let ty = shape(&l::Type::Adt(l::Adt {
                            id: a.id,
                            generics: a.generics.clone(),
                            builtin: a.builtin.clone(),
                        }))?;
                        let fields = match ty {
                            Shape::Unit => &[][..],
                            Shape::Record(id) => {
                                layouts.get(&id).ok_or("unknown aggregate")?.as_slice()
                            }
                            _ => return Err("bad aggregate".into()),
                        };
                        if args.len() != fields.len() {
                            return Err("aggregate arity mismatch".into());
                        }
                        for (a, t) in args.iter().zip(fields) {
                            if operand(a, locals, layouts, &initialized)? != *t {
                                return Err("aggregate field mismatch".into());
                            }
                        }
                        ty
                    }
                    _ => return Err("unsupported storage-plan rvalue".into()),
                };
                if actual != dst.shape {
                    return Err("assignment shape mismatch".into());
                }
                if dst.dereference
                    && matches!(
                        locals.get(&dst.local),
                        Some(Shape::Reference {
                            access: Access::Shared,
                            ..
                        })
                    )
                {
                    return Err("write through shared reference".into());
                }
                initialized.insert(dst.local);
            }
            l::StatementKind::Call(call) => {
                if call.call.safety != Value::String("Inherit".into()) {
                    return Err("call requires explicit inherited safety".into());
                }
                let l::Function::Regular(f) = &call.call.func;
                empty_except_regions(&f.generics)?;
                let l::FunctionKind::Fun(id) = f.kind;
                let d = decls.get(&id).ok_or("missing private callee")?;
                let (args, result) = signature(d)?;
                if args.len() != call.call.args.len() {
                    return Err("private call arity mismatch".into());
                }
                let mut consumed = BTreeSet::new();
                for (a, t) in call.call.args.iter().zip(args) {
                    if !compatible(&operand(a, locals, layouts, &initialized)?, &t) {
                        return Err("private call argument mismatch".into());
                    }
                    if let l::Operand::Move(p) = a {
                        let q = place(p, locals, layouts)?;
                        if matches!(q.shape, Shape::Reference { .. }) {
                            if q.dereference || q.field.is_some() || !initialized.contains(&q.local)
                            {
                                return Err("uninitialized call reference".into());
                            }
                            if !consumed.insert(q.local) {
                                return Err("duplicate reference move".into());
                            }
                        }
                    }
                }
                if pending.is_some_and(|id| !consumed.contains(&id)) {
                    return Err("reserved borrow not consumed by immediate call".into());
                }
                let destination = place(&call.dest, locals, layouts)?;
                if destination.dereference
                    || destination.field.is_some()
                    || !matches!(destination.shape, Shape::U32 | Shape::Bool | Shape::Unit)
                {
                    return Err("call destination requires scalar/unit local".into());
                }
                if matches!(result, Shape::Reference { .. }) || destination.shape != result {
                    return Err("private call result mismatch".into());
                }
                let Some((last, prefix)) = call.on_unwind.statements.split_last() else {
                    return Err("missing unwind resume".into());
                };
                if !matches!(last.kind,l::StatementKind::UnwindResume)||prefix.iter().any(|s|!matches!(s.kind,l::StatementKind::StorageDead(id) if locals.contains_key(&id))){return Err("nontrivial unwind effects".into());}
                for id in consumed {
                    references.remove(&id);
                    initialized.remove(&id);
                }
                initialized.insert(destination.local);
                pending = None;
                plan.callees.insert(id);
            }
            l::StatementKind::Return => {
                if pending.is_some() {
                    return Err("unconsumed two-phase borrow".into());
                }
                if !initialized.contains(&0) {
                    return Err("return value uninitialized".into());
                }
                returned = true;
            }
            _ => return Err("storage plan refuses drop/loop or unsupported effect".into()),
        }
    }
    if pending.is_some() {
        return Err("unfinished two-phase reservation".into());
    }
    if !returned {
        return Err("straight-line storage plan requires return".into());
    }
    Ok(())
}

/// Admission policy layered on the retained structural planner. One inherited
/// writable capability is suspended by one explicit loan and restored only by
/// its known closed call. No public references, callbacks or disjoint aliases.
pub(crate) fn analyze_for_lowering(source: &l::Source, roots: &[l::Id]) -> Result<StoragePlan> {
    let plan = analyze(source, roots)?;
    let declarations: BTreeMap<_, _> = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .map(|d| (d.def_id, d))
        .collect();
    let types: BTreeMap<_, _> = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .map(|d| (d.def_id, d))
        .collect();
    for function in &plan.functions {
        let declaration = declarations[&function.declaration];
        let references: Vec<_> = function
            .parameters
            .iter()
            .filter(|s| matches!(s, Shape::Reference { .. }))
            .collect();
        if references.len() > 1
            || references.iter().any(|s| {
                !matches!(
                    s,
                    Shape::Reference {
                        access: Access::Writable,
                        ..
                    }
                )
            })
            || function
                .parameters
                .iter()
                .any(|s| matches!(s, Shape::Record(_)))
            || matches!(function.result, Shape::Record(_) | Shape::Reference { .. })
        {
            return Err(
                "storage admission requires one private writable reference and scalar values"
                    .into(),
            );
        }
        check_region_binders(declaration, references.len())?;
        check_inherent_identity(declaration, &types)?;
        let l::Body::Structured(body) =
            serde_json::from_value(declaration.body.clone()).map_err(|e| e.to_string())?
        else {
            return Err("storage admission requires structured body".into());
        };
        let count = declaration.body["Structured"]["bound_body_regions"]
            .as_u64()
            .ok_or("storage admission requires body region metadata")?;
        for local in &body.locals.locals {
            if let l::Type::Ref(region, _, _) = local.ty.get()
                && (!matches!(region.as_object(),Some(o) if o.len()==1)
                    || region["Body"].as_u64().is_none_or(|n| n >= count))
            {
                return Err("storage local region is unknown or out of scope".into());
            }
        }
        let mut owners = owner_liveness::OwnerLiveness::new(&body)?;
        let mut reserved = None;
        let mut chain = BTreeSet::new();
        let mut live_references: BTreeSet<_> = function
            .parameters
            .iter()
            .enumerate()
            .filter_map(|(i, p)| matches!(p, Shape::Reference { .. }).then_some(i + 1))
            .collect();
        for (position, statement) in body.body.statements.iter().enumerate() {
            owners.check(statement)?;
            match &statement.kind {
                l::StatementKind::Assign(dest, l::Rvalue::Ref(borrow)) => {
                    if !matches!(borrow.kind, l::BorrowKind::Mut | l::BorrowKind::TwoPhaseMut) {
                        return Err("storage admission refuses readonly loans".into());
                    }
                    let l::PlaceKind::Local(id) = dest.kind else {
                        return Err("storage loan requires a local destination".into());
                    };
                    if id <= function.parameters.len()
                        || live_references.contains(&id)
                        || !chain.insert(id)
                    {
                        return Err("storage loan requires a fresh temporary capability".into());
                    }
                    if let Some(parent) = reserved
                        && !matches!(&borrow.place.kind,l::PlaceKind::Projection(base,l::Projection::Deref) if matches!(base.kind,l::PlaceKind::Local(id) if id==parent))
                    {
                        return Err("storage admission refuses competing loans".into());
                    }
                    live_references.insert(id);
                    reserved = Some(id);
                }
                l::StatementKind::Call(call) => {
                    let l::Function::Regular(reference) = &call.call.func;
                    let l::FunctionKind::Fun(id) = reference.kind;
                    let callee = declarations.get(&id).ok_or("unknown storage callee")?;
                    let regions = reference
                        .generics
                        .get("regions")
                        .ok_or("storage call missing regions")?;
                    if reference.generics.len() != 4
                        || !["types", "const_generics", "trait_refs"]
                            .iter()
                            .all(|k| reference.generics.get(*k).is_some_and(Vec::is_empty))
                        || regions.len() != callee.generics.get("regions").map_or(0, Vec::len)
                        || regions.iter().any(|r| {
                            r.as_object().is_none_or(|o| o.len() != 1)
                                || r["Body"].as_u64().is_none_or(|n| n >= count)
                        })
                    {
                        return Err("storage call region instantiation mismatch".into());
                    }
                    let mut consumed = vec![];
                    for argument in &call.call.args {
                        if let l::Operand::Move(place) | l::Operand::Copy(place, _) = argument
                            && matches!(shape(place.ty.get())?, Shape::Reference { .. })
                        {
                            let l::Operand::Move(l::Place {
                                kind: l::PlaceKind::Local(local),
                                ..
                            }) = argument
                            else {
                                return Err("storage call requires one explicit loan move".into());
                            };
                            consumed.push(*local);
                        }
                    }
                    if consumed.len() > 1
                        || (reserved.is_some() && consumed.as_slice() != reserved.as_slice())
                        || (reserved.is_none() && !consumed.is_empty())
                    {
                        return Err("storage call must consume exactly its reserved loan".into());
                    }
                    for id in consumed {
                        live_references.remove(&id);
                    }
                    chain.clear();
                    reserved = None;
                }
                l::StatementKind::StorageLive(local) | l::StatementKind::StorageDead(local)
                    if reserved.is_none() =>
                {
                    live_references.remove(local);
                }
                l::StatementKind::StorageLive(local) | l::StatementKind::StorageDead(local)
                    if reserved.is_some() =>
                {
                    if !matches!(
                        body.locals
                            .locals
                            .iter()
                            .find(|l| l.index == *local)
                            .map(|l| shape(l.ty.get()))
                            .transpose()?,
                        Some(Shape::U32 | Shape::Bool)
                    ) {
                        return Err(
                            "storage reservation permits only scalar lifetime markers".into()
                        );
                    }
                }
                l::StatementKind::Assign(dest, l::Rvalue::Use(operand, _))
                    if reserved.is_some() =>
                {
                    if !matches!(dest.kind, l::PlaceKind::Local(_))
                        || !matches!(shape(dest.ty.get())?, Shape::U32 | Shape::Bool)
                        || !matches!(
                            operand,
                            l::Operand::Const(_)
                                | l::Operand::Move(l::Place {
                                    kind: l::PlaceKind::Local(_),
                                    ..
                                })
                                | l::Operand::Copy(
                                    l::Place {
                                        kind: l::PlaceKind::Local(_),
                                        ..
                                    },
                                    _
                                )
                        )
                    {
                        return Err(
                            "storage reservation permits only inert local scalar preparation"
                                .into(),
                        );
                    }
                }
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(place)) if reserved.is_some() => {
                    if !matches!(place.kind, l::PlaceKind::Local(_))
                        || !matches!(shape(place.ty.get())?, Shape::U32 | Shape::Bool)
                    {
                        return Err("storage reservation forbids reading a borrowed base".into());
                    }
                }
                _ if reserved.is_some() => {
                    return Err("storage reservation must end at its next typed call".into());
                }
                _ => {}
            }
            owners.observe(position, statement)?;
        }
        if reserved.is_some() {
            return Err("storage loan is not consumed".into());
        }
    }
    fn visit(
        id: l::Id,
        functions: &BTreeMap<l::Id, &FunctionPlan>,
        active: &mut BTreeSet<l::Id>,
        done: &mut BTreeSet<l::Id>,
    ) -> Result<()> {
        if done.contains(&id) {
            return Ok(());
        }
        if !active.insert(id) {
            return Err("storage admission refuses recursive capability calls".into());
        }
        for callee in &functions[&id].callees {
            visit(*callee, functions, active, done)?;
        }
        active.remove(&id);
        done.insert(id);
        Ok(())
    }
    let functions = plan.functions.iter().map(|p| (p.declaration, p)).collect();
    let mut done = BTreeSet::new();
    for id in roots {
        visit(*id, &functions, &mut BTreeSet::new(), &mut done)?;
    }
    Ok(plan)
}
fn check_region_binders(d: &l::Declaration, references: usize) -> Result<()> {
    if d.generics.len() != 6
        || ![
            "types",
            "const_generics",
            "trait_clauses",
            "outlives",
            "trait_type_constraints",
        ]
        .iter()
        .all(|k| d.generics.get(*k).is_some_and(Vec::is_empty))
    {
        return Err("storage admission requires exact region-only binders".into());
    }
    let regions = d
        .generics
        .get("regions")
        .ok_or("storage declaration missing regions")?;
    if regions.len() != references {
        return Err("storage reference and region binder counts differ".into());
    }
    for (index, r) in regions.iter().enumerate() {
        if r != &serde_json::json!({"index":index,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true})
        {
            return Err("unsupported storage region declaration".into());
        }
    }
    let signature: l::Signature =
        serde_json::from_value(d.signature.clone()).map_err(|e| e.to_string())?;
    let mut index = 0;
    for input in signature.inputs {
        if let l::Type::Ref(region, _, _) = input.get() {
            if region != &serde_json::json!({"Var":{"Free":index}}) {
                return Err("storage signature has unknown region binder".into());
            }
            index += 1;
        }
    }
    Ok(())
}
fn check_inherent_identity(
    d: &l::Declaration,
    types: &BTreeMap<l::Id, &l::TypeDeclaration>,
) -> Result<()> {
    if d.src == "Normal" {
        if d.item_meta.name.is_empty() || d.item_meta.name.iter().any(|p| p.ident().is_none()) {
            return Err("storage normal callee must have a plain declaration path".into());
        }
        return Ok(());
    }
    let raw = d
        .src
        .pointer("/InherentImpl/self_ty")
        .ok_or("unsupported storage callee source")?;
    let ty: l::Untagged<l::Type> =
        serde_json::from_value(raw.clone()).map_err(|_| "invalid storage Self type")?;
    let Shape::Record(id) = shape(ty.get())? else {
        return Err("storage inherent Self must be record".into());
    };
    let owner = types.get(&id).ok_or("unknown storage Self declaration")?;
    let name = &d.item_meta.name;
    let expected = serde_json::json!({"Impl":{"Ty":{"params":{"regions":[],"types":[],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]},"skip_binder":raw,"kind":"InherentImplBlock"}}});
    if name.len() < 2
        || owner.item_meta.name.is_empty()
        || d.src != serde_json::json!({"InherentImpl":{"self_ty":raw}})
        || name.len() != owner.item_meta.name.len() + 1
        || !matches!(&name[name.len()-2],l::PathPart::Other(value) if value==&expected)
        || name.last().and_then(l::PathPart::ident).is_none()
        || !name[..name.len() - 2]
            .iter()
            .zip(&owner.item_meta.name)
            .all(|(a, b)| a.ident().is_some() && a.ident() == b.ident())
    {
        return Err("storage inherent path and Self identity mismatch".into());
    }
    Ok(())
}
