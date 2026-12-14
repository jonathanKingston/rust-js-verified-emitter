//! Experimental control flow around scalar Core operations. All calls form
//! a DAG, so each function can use fixed, disjoint slots even in loops.
mod branches;
mod columns;
mod compact;
mod encode;
mod init;
#[path = "../../runtime/isa.rs"]
mod isa;
mod late;
mod matching;
mod shared;
use super::{Result, llbc as l};
use core_ir as c;
use isa::*;
use shared::Step;
use std::collections::{BTreeMap, BTreeSet};

type Slot = usize;
const NONE: Slot = 0;
const LENGTH: Slot = 1;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Ty {
    Word,
    Flag,
    Byte,
    Size,
    Slice,
    RefByte,
    StaticRef,
    Adt(usize),
    Format,
}
use Ty::*;

fn uint(w: &str) -> Result<Ty> {
    match w {
        "U32" => Ok(Word),
        "U8" => Ok(Byte),
        "Usize" => Ok(Size),
        _ => Err("unknown unsigned type".into()),
    }
}
fn ty(t: &l::Type) -> Result<Ty> {
    use l::{IntegerType as I, Mutability::Shared, Scalar as S, Type::*};
    Ok(match t {
        Scalar(S::Integer(I::Unsigned(w))) => uint(w)?,
        Scalar(S::Bool) => Flag,
        Ref(_, inner, Shared) => match inner.get() {
            Slice(b, None) if ty(b.get())? == Byte => Ty::Slice,
            Scalar(_) if ty(inner.get())? == Byte => RefByte,
            Ref(..) if ty(inner.get())? == Ty::Slice => StaticRef,
            Adt(a) if a.builtin.as_deref() == Some("Str") => Format,
            _ => return Err("expected shared byte slice or element".into()),
        },
        Adt(a) if a.builtin.is_none() && a.generics.values().all(Vec::is_empty) => Ty::Adt(a.id),
        Adt(a) if a.generics.get("regions").is_some_and(|r| !r.is_empty()) => Format,
        _ => return Err("unsupported stream local".into()),
    })
}
fn scalar(t: Ty) -> Result<c::Type> {
    Ok(match t {
        Word => c::Type::UInt(c::UInt::U32),
        Byte => c::Type::UInt(c::UInt::U8),
        Size => c::Type::UInt(c::UInt::Usize),
        Flag => c::Type::Bool,
        _ => return Err("expected scalar".into()),
    })
}

#[derive(Clone, Debug)]
struct Layout {
    args: Vec<(Ty, Slot)>,
    result: Ty,
    output: Slot,
    end: Slot,
    fields: Vec<(String, Ty)>,
    label: usize,
}
#[derive(Clone, Copy, Debug)]
struct Ins {
    op: u8,
    dst: Slot,
    x: Slot,
    y: Slot,
    label: usize,
}
const LABEL: u8 = 255;
impl Ins {
    fn new(op: u8, dst: Slot, x: Slot, y: Slot) -> Self {
        Self {
            op,
            dst,
            x,
            y,
            label: 0,
        }
    }
    fn jump(op: u8, label: usize, x: Slot, y: Slot) -> Self {
        Self {
            label,
            ..Self::new(op, 0, x, y)
        }
    }
}
struct Program<'a> {
    src: &'a l::Translated,
    table: Option<usize>,
    data: Vec<u8>,
    // A slice local is either a reborrow of the argument or of the static
    // table. Reject assignments that would change its provenance.
    slices: BTreeMap<Slot, bool>,
    layouts: BTreeMap<usize, Layout>,
    active: BTreeSet<usize>,
    slots: usize,
    labels: usize,
    pool: BTreeMap<u32, Slot>,
    code: Vec<Ins>,
    draft: Option<shared::Draft>,
    exports: Vec<(String, Layout)>,
}

impl Program<'_> {
    fn slots(&mut self, n: usize) -> Slot {
        let pos = self.slots;
        self.slots += n;
        pos
    }
    fn label(&mut self) -> usize {
        self.labels += 1;
        self.labels
    }
    // Keep the old modes independent of the whole-function validator.
    // In shared mode, no register instruction is issued before validation.
    fn emit(&mut self, step: Step) {
        if let Some(draft) = &mut self.draft {
            draft.body.push(step);
        } else {
            step.assemble(&mut self.code, &self.layouts);
        }
    }
    fn mark(&mut self, l: usize) {
        self.emit(Step::Label(l))
    }
    fn jump(&mut self, l: usize) {
        self.emit(Step::Jump(l))
    }
    fn constant(&mut self, n: u32) -> Slot {
        if let Some(&s) = self.pool.get(&n) {
            return s;
        }
        let s = self.slots(1);
        self.pool.insert(n, s);
        s
    }
    // Charon expands a static byte string to an array literal, two shared
    // borrows and a core::array::as_slice conversion. Admit only that shape.
    fn load_static(&mut self, id: usize) -> Result<()> {
        if let Some(existing) = self.table {
            if existing != id {
                return Err("multiple static slices".into());
            }
            return Ok(());
        }
        let g = self
            .src
            .global_decls
            .get(id)
            .and_then(Option::as_ref)
            .ok_or("missing static")?;
        let init = &g.value["Untagged"]["kind"]["Call"];
        if g.global_kind["Static"]["is_mut"] != false
            || init[1].as_array().is_none_or(|a| !a.is_empty())
        {
            return Err("expected immutable byte string".into());
        }
        let fid = init[0]["kind"]["Fun"]
            .as_u64()
            .ok_or("missing initializer")? as usize;
        let f = self
            .src
            .fun_decls
            .get(fid)
            .and_then(Option::as_ref)
            .ok_or("missing initializer body")?;
        if f.src["GlobalInitializer"]["id"] != id {
            return Err("wrong initializer".into());
        }
        let l::Body::Structured(body) = serde_json::from_value(f.body.clone())? else {
            return Err("static body".into());
        };
        use l::{Operand as O, PlaceKind as K, Rvalue as R, StatementKind::*};
        let effects: Vec<_> = body
            .body
            .statements
            .iter()
            .map(|s| &s.kind)
            .filter(|s| !matches!(s, StorageLive(_) | StorageDead(_)))
            .collect();
        let [
            Assign(array, R::Aggregate(l::Aggregate::Array(t, _, _), values)),
            Assign(first, R::Ref(a)),
            Assign(second, R::Ref(b)),
            Call(call),
            Return,
        ] = effects.as_slice()
        else {
            return Err("unexpected static initializer".into());
        };
        let l::PlaceKind::Projection(base, l::Projection::Deref) = &b.place.kind else {
            return Err("static reborrow".into());
        };
        let [O::Move(arg)] = call.call.args.as_slice() else {
            return Err("static receiver".into());
        };
        let path: Vec<_> = self
            .src
            .fun_decls
            .get(target(&call.call))
            .and_then(Option::as_ref)
            .ok_or("array conversion")?
            .item_meta
            .name
            .iter()
            .map(|p| p.ident().unwrap_or("*"))
            .collect();
        let same = |p: &l::Place, q: &l::Place| matches!((&p.kind,&q.kind),(K::Local(i),K::Local(j)) if i==j);
        if ty(t.get())? != Byte
            || path != ["core", "array", "*", "as_slice"]
            || !matches!(call.dest.kind, K::Local(0))
            || !same(array, &a.place)
            || !same(first, base)
            || !same(second, arg)
            || !matches!(
                (&a.kind, &b.kind),
                (l::BorrowKind::Shared, l::BorrowKind::Shared)
            )
        {
            return Err("unsupported static conversion".into());
        }
        for v in values {
            if let O::Const(v) = v
                && let l::ConstantKind::Integer(l::IntegerConstant::Unsigned(w, n)) = &v.get().kind
                && w == "U8"
            {
                self.data.push(n.parse()?);
            } else {
                return Err("expected byte literal".into());
            }
        }
        self.table = Some(id);
        Ok(())
    }
    fn record(&self, t: Ty) -> Result<Vec<(String, Ty)>> {
        let Adt(id) = t else { return Ok(vec![]) };
        let d = self
            .src
            .type_decls
            .get(id)
            .and_then(Option::as_ref)
            .ok_or("unknown ADT")?;
        if !d.item_meta.is_local || d.def_id != id {
            return Err("foreign ADT".into());
        }
        if d.kind.get("Enum").is_some() {
            return Ok(vec![]);
        }
        let l::RecordKind::Struct(fields) = serde_json::from_value(d.kind.clone())?;
        if fields.is_empty() {
            return Err("empty record".into());
        }
        fields
            .into_iter()
            .map(|f| {
                let t = ty(f.ty.get())?;
                if !matches!(t, Word | Flag) || f.name == "__proto__" {
                    return Err("unsupported output field".into());
                }
                Ok((f.name, t))
            })
            .collect()
    }
    fn variants(&self, t: Ty) -> Result<Vec<u32>> {
        let Adt(id) = t else {
            return Err("expected enum".into());
        };
        let d = self
            .src
            .type_decls
            .get(id)
            .and_then(Option::as_ref)
            .ok_or("unknown enum")?;
        let variants: Vec<l::EnumVariant> = serde_json::from_value(d.kind["Enum"].clone())?;
        let mut tags = vec![];
        for v in variants {
            let l::IntegerConstant::Unsigned(w, n) = v.discriminant else {
                return Err("signed enum tag".into());
            };
            if v.id != tags.len() || w != "U32" || !v.fields.is_empty() || !d.item_meta.is_local {
                return Err("expected unit u32 variants".into());
            }
            tags.push(n.parse()?);
        }
        Ok(tags)
    }
    fn function(&mut self, id: usize) -> Result<Layout> {
        if !self.active.insert(id) {
            return Err("recursive stream call".into());
        }
        if let Some(done) = self.layouts.get(&id) {
            self.active.remove(&id);
            return Ok(done.clone());
        }
        let f = self
            .src
            .fun_decls
            .get(id)
            .and_then(Option::as_ref)
            .ok_or("missing function")?;
        let signature: l::Signature = serde_json::from_value(f.signature.clone())?;
        if f.def_id != id
            || f.src != "Normal"
            || !f.item_meta.is_local
            || f.item_meta.is_extern
            || signature.is_variadic
            || f.generics
                .iter()
                .any(|(k, v)| k != "regions" && !v.is_empty())
        {
            return Err("unsupported function".into());
        }
        let l::Body::Structured(body) = serde_json::from_value(f.body.clone())? else {
            return Err("no structured body".into());
        };
        let mut locals = vec![];
        for l in &body.locals.locals {
            if l.index != locals.len() {
                return Err("noncontiguous locals".into());
            }
            let t = ty(l.ty.get())?;
            let width = self.record(t)?.len().max(1);
            locals.push((t, self.slots(width)));
        }
        let n = signature.inputs.len();
        if locals.len() <= n
            || body.locals.arg_count != n
            || locals[0].0 != ty(signature.output.get())?
        {
            return Err("bad signature".into());
        }
        for (i, p) in signature.inputs.iter().enumerate() {
            let t = ty(p.get())?;
            if t != locals[i + 1].0 || !(matches!(t, Word | Flag | Byte) || (t == Slice && i == 0))
            {
                return Err("bad parameter".into());
            }
        }
        if n > 0 && locals[1].0 == Slice {
            self.slices.insert(locals[1].1, false);
        }
        let (result, output) = locals[0];
        let layout = Layout {
            result,
            output,
            fields: self.record(result)?,
            end: self.slots,
            args: locals[1..=n].to_vec(),
            label: self.label(),
        };
        // Compile callees first. No register is shared by caller and callee.
        let mut ids = BTreeSet::new();
        dependencies(&body.body, &mut ids);
        for target in ids {
            let d = self
                .src
                .fun_decls
                .get(target)
                .and_then(Option::as_ref)
                .ok_or("bad callee")?;
            if d.item_meta.is_local {
                self.function(target)?;
            }
        }
        if let Some(mut draft) = self.draft.take() {
            draft.begin(shared::signature(self, id, &layout, &locals)?);
            self.draft = Some(draft);
        }
        self.mark(layout.label);
        let mut lower = Lower { p: self, locals };
        lower
            .block(&body.body, &mut Vec::new())
            .map_err(|e| format!("function {id}: {e}"))?;
        // Never allow an accidental fallthrough into another function.
        let closed = if let Some(draft) = &self.draft {
            matches!(
                draft.body.last(),
                Some(Step::Return | Step::Trap | Step::Jump(_))
            )
        } else {
            matches!(self.code.last().unwrap().op, RET | TRAP | JMP)
        };
        if !closed {
            self.emit(Step::Trap)
        }
        if let Some(draft) = &mut self.draft {
            draft.end();
        }
        self.active.remove(&id);
        self.layouts.insert(id, layout.clone());
        Ok(layout)
    }
}

fn target(call: &l::Call) -> usize {
    let l::Function::Regular(f) = &call.func;
    let l::FunctionKind::Fun(id) = f.kind;
    id
}
fn dependencies(b: &l::Block, out: &mut BTreeSet<usize>) {
    for s in &b.statements {
        match &s.kind {
            l::StatementKind::Call(c) => {
                out.insert(target(&c.call));
            }
            l::StatementKind::Switch(s) => {
                for b in &s.branches {
                    dependencies(b, out)
                }
            }
            l::StatementKind::Loop(b) => dependencies(b, out),
            _ => {}
        }
    }
}
struct Lower<'a, 'b> {
    p: &'a mut Program<'b>,
    locals: Vec<(Ty, Slot)>,
}
impl Lower<'_, '_> {
    fn local(&self, p: &l::Place) -> Result<(Ty, Slot)> {
        let l::PlaceKind::Local(i) = p.kind else {
            return Err("expected local".into());
        };
        let v = *self.locals.get(i).ok_or("unknown local")?;
        if v.0 != ty(p.ty.get())? {
            return Err("wrong local type".into());
        }
        Ok(v)
    }
    fn place(&self, p: &l::Place) -> Result<(Ty, Slot)> {
        let l::PlaceKind::Projection(base, proj) = &p.kind else {
            return self.local(p);
        };
        let (t, s) = self.local(base)?;
        let v = match proj {
            l::Projection::Deref if t == RefByte => (Byte, s),
            l::Projection::Field(None, i) => {
                let fields = self.p.record(t)?;
                (fields.get(*i).ok_or("unknown field")?.1, s + i)
            }
            _ => return Err("unsupported projection".into()),
        };
        if v.0 != ty(p.ty.get())? {
            return Err("projection type".into());
        }
        Ok(v)
    }
    fn literal(&mut self, v: &l::Constant) -> Result<(Ty, Slot)> {
        let (t, n) = match &v.kind {
            l::ConstantKind::Bool(b) => (Flag, u32::from(*b)),
            l::ConstantKind::Integer(l::IntegerConstant::Unsigned(w, n)) => {
                let t = uint(w)?;
                let n = n.parse()?;
                if t == Byte && n > 255 {
                    return Err("invalid byte".into());
                }
                (t, n)
            }
            l::ConstantKind::Discriminant(a, i) => {
                let t = Adt(a.id);
                return Ok((
                    t,
                    self.p
                        .constant(*self.p.variants(t)?.get(*i).ok_or("bad variant")?),
                ));
            }
            _ => return Err("unsupported literal".into()),
        };
        if t != ty(v.ty.get())? {
            return Err("literal type".into());
        }
        Ok((t, self.p.constant(n)))
    }
    fn arg(&mut self, o: &l::Operand) -> Result<(Ty, Slot)> {
        match o {
            l::Operand::Move(p) | l::Operand::Copy(p, _) => self.place(p),
            l::Operand::Const(v) => self.literal(v.get()),
        }
    }
    fn copy(&mut self, d: (Ty, Slot), s: (Ty, Slot)) -> Result<()> {
        if d.0 != s.0 || !self.p.record(d.0)?.is_empty() || matches!(d.0, Slice | Format | RefByte)
        {
            return Err("unsupported copy".into());
        }
        self.p.emit(Step::Copy(d.1, s.1));
        Ok(())
    }
    // One validated scalar kernel per pure expression. Loop edges, memory
    // effects and call boundaries belong to this experimental outer IR.
    fn eval(&mut self, d: (Ty, Slot), op: c::Operation, args: &[(Ty, Slot)]) -> Result<()> {
        let parameters = args
            .iter()
            .map(|a| scalar(a.0))
            .collect::<Result<Vec<_>>>()?;
        let result = c::ValueId(args.len());
        let b = c::Block {
            parameters: parameters
                .iter()
                .enumerate()
                .map(|(i, &t)| (c::ValueId(i), t))
                .collect(),
            instructions: vec![c::Instruction {
                result,
                operation: op,
            }],
            terminator: c::Terminator::Return(result),
        };
        let validated = c::Function {
            parameters,
            result: scalar(d.0)?,
            blocks: vec![b],
        }
        .validate(c::PointerWidth::Bits64)?;
        let step = Step::scalar(d.1, validated, args.iter().map(|a| a.1).collect())?;
        self.p.emit(step);
        Ok(())
    }
    fn assign(&mut self, p: &l::Place, r: &l::Rvalue) -> Result<()> {
        use c::{Operation as Op, ValueId as V};
        use l::{BinaryOp as B, Rvalue::*, UnaryOp as U};
        let d = self.local(p)?;
        match r {
            Use(o, _) => {
                let s = self.arg(o)?;
                self.copy(d, s)?;
            }
            BinaryOp(op, a, b) => {
                let x = self.arg(a)?;
                let y = self.arg(b)?;
                let op = match op {
                    B::Add(l::Overflow::Panic)
                    | B::Sub(l::Overflow::Panic)
                    | B::Rem(l::Overflow::Panic) => Op::Binary {
                        ty: c::UInt::U32,
                        op: match op {
                            B::Add(_) => c::Arithmetic::Add,
                            B::Sub(_) => c::Arithmetic::Sub,
                            B::Rem(_) => c::Arithmetic::Rem,
                            _ => unreachable!(),
                        },
                        overflow: c::Overflow::Checked,
                        left: V(0),
                        right: V(1),
                    },
                    _ => Op::Compare {
                        ty: scalar(x.0)?,
                        op: match op {
                            B::Eq => c::Comparison::Equal,
                            B::Ne => c::Comparison::NotEqual,
                            B::Gt => c::Comparison::Greater,
                            B::Lt => c::Comparison::Less,
                            _ => return Err("binary operation".into()),
                        },
                        left: V(0),
                        right: V(1),
                    },
                };
                self.eval(d, op, &[x, y])?
            }
            UnaryOp(op, a) => {
                let x = self.arg(a)?;
                let op = match op {
                    U::Neg(_) => return Err("unary negation".into()),
                    U::Not => Op::Not(V(0)),
                    U::Cast(t) => {
                        let c::Type::UInt(target) = scalar(ty(t)?)? else {
                            return Err("cast".into());
                        };
                        Op::Cast {
                            value: V(0),
                            target,
                        }
                    }
                };
                self.eval(d, op, &[x])?
            }
            Ref(b) if matches!(b.kind, l::BorrowKind::Shared) && d.0 == StaticRef => {
                let l::PlaceKind::Global(g) = &b.place.kind else {
                    return Err("expected static".into());
                };
                self.p.load_static(g.id)?;
            }
            Ref(b) if matches!(b.kind, l::BorrowKind::Shared) && d.0 == Slice => {
                let l::PlaceKind::Projection(base, l::Projection::Deref) = &b.place.kind else {
                    return Err("slice reborrow".into());
                };
                let is_static =
                    if let l::PlaceKind::Projection(inner, l::Projection::Deref) = &base.kind {
                        if self.local(inner)?.0 != StaticRef || self.p.table.is_none() {
                            return Err("invalid static".into());
                        }
                        true
                    } else {
                        *self
                            .p
                            .slices
                            .get(&self.local(base)?.1)
                            .ok_or("unknown slice")?
                    };
                if self
                    .p
                    .slices
                    .insert(d.1, is_static)
                    .is_some_and(|old| old != is_static)
                {
                    return Err("ambiguous slice".into());
                }
            }
            Ref(b)
                if d.0 == Format
                    && matches!(b.kind, l::BorrowKind::Shared)
                    && matches!(b.place.kind, l::PlaceKind::Global(_)) => {}
            Aggregate(l::Aggregate::Adt(a, variant, None), args) if d.0 == Adt(a.id) => {
                if let Some(i) = variant {
                    if !args.is_empty() {
                        return Err("enum payload".into());
                    }
                    let n = *self.p.variants(d.0)?.get(*i).ok_or("unknown variant")?;
                    let value = self.p.constant(n);
                    self.copy(d, (d.0, value))?;
                } else {
                    let fields = self.p.record(d.0)?;
                    if fields.len() != args.len() || fields.is_empty() || d.1 != self.locals[0].1 {
                        return Err("record construction".into());
                    }
                    for (i, o) in args.iter().enumerate() {
                        let v = self.arg(o)?;
                        self.copy((fields[i].1, d.1 + i), v)?;
                    }
                }
            }
            _ => return Err("unsupported stream rvalue".into()),
        }
        Ok(())
    }
    fn call(&mut self, call: &l::CallStatement) -> Result<()> {
        if call.on_unwind.statements.iter().any(|s| {
            !matches!(
                s.kind,
                l::StatementKind::StorageDead(_)
                    | l::StatementKind::UndefinedBehavior
                    | l::StatementKind::UnwindResume
            )
        }) {
            return Err("unwind effects".into());
        }
        let d = self.local(&call.dest)?;
        let id = target(&call.call);
        let args = call
            .call
            .args
            .iter()
            .map(|o| self.arg(o))
            .collect::<Result<Vec<_>>>()?;
        if let Some(f) = self.p.layouts.get(&id).cloned() {
            if args.len() != f.args.len() || d.0 != f.result {
                return Err("call signature".into());
            }
            let mut values = Vec::new();
            for (&dst, src) in f.args.iter().zip(args) {
                if dst.0 != Slice || src.0 != Slice {
                    if dst.0 != src.0 {
                        return Err("call argument type".into());
                    }
                    values.push(src.1);
                } else if self.p.slices.get(&src.1) != Some(&false) {
                    return Err("expected input slice".into());
                }
            }
            self.p.emit(Step::Call {
                callee: id,
                args: values,
                dst: d.1,
            });
        } else {
            let f = self.p.src.fun_decls[id]
                .as_ref()
                .ok_or("missing external")?;
            let path: Vec<_> = f
                .item_meta
                .name
                .iter()
                .map(|p| p.ident().unwrap_or("*"))
                .collect();
            match (path.as_slice(), args.as_slice(), d.0) {
                (["core", "slice", "*", "len"], [(Slice, s)], Size) => {
                    let n = if *self.p.slices.get(s).ok_or("missing slice")? {
                        self.p.constant(self.p.data.len().try_into()?)
                    } else {
                        LENGTH
                    };
                    self.p.emit(Step::Copy(d.1, n))
                }
                (["core", "slice", "index", "*", "index"], [(Size, x), (Slice, s)], RefByte) => {
                    let table = *self.p.slices.get(s).ok_or("missing slice")?;
                    self.p.emit(Step::Read {
                        dst: d.1,
                        index: *x,
                        table,
                    })
                }
                (["core", "fmt", "*", "from_str"], [(Format, _)], Format) => {}
                _ => return Err(format!("unsupported call {path:?}").into()),
            }
        }
        Ok(())
    }
    fn block(&mut self, b: &l::Block, loops: &mut Vec<(usize, usize)>) -> Result<()> {
        use l::StatementKind::*;
        for s in &b.statements {
            match &s.kind {
                // Matching a dereferenced byte introduces a non-executing
                // PlaceMention. The preceding slice index still traps.
                StorageLive(_)
                | StorageDead(_)
                | PlaceMention(_)
                | Borrowck(l::Borrowck::FakeRead(_)) => {}
                Assign(p, r) => self.assign(p, r)?,
                Call(call) => self.call(call)?,
                Panic(_) => self.p.emit(Step::Trap),
                Return => self.p.emit(Step::Return),
                Loop(inner) => {
                    let (start, end) = (self.p.label(), self.p.label());
                    self.p.mark(start);
                    loops.push((start, end));
                    self.block(inner, loops)?;
                    loops.pop();
                    self.p.jump(start);
                    self.p.mark(end);
                }
                // Charon counts from the innermost loop, even when it
                // reconstructs a non-local continue from an early return.
                Break(depth) | Continue(depth) => {
                    let &(start, end) =
                        loops.iter().rev().nth(*depth).ok_or("invalid loop depth")?;
                    self.p.jump(if matches!(s.kind, Break(_)) {
                        end
                    } else {
                        start
                    });
                }
                Switch(sw) => {
                    let (t, x) = match &sw.data.scrutinee {
                        l::Scrutinee::Value(o) => self.arg(o)?,
                        l::Scrutinee::Discriminant(p) => self.local(p)?,
                    };
                    let labels: Vec<_> = sw.branches.iter().map(|_| self.p.label()).collect();
                    let end = self.p.label();
                    for (tag, i) in &sw.data.branches {
                        let (tt, y) = self.literal(tag.get())?;
                        if tt != t {
                            return Err("mistyped switch".into());
                        }
                        self.p
                            .emit(Step::IfEqual(x, y, *labels.get(*i).ok_or("unknown arm")?));
                    }
                    if let Some(i) = sw.data.fallback {
                        self.p.jump(*labels.get(i).ok_or("unknown fallback")?);
                    } else {
                        self.p.emit(Step::Trap)
                    }
                    for (&label, arm) in labels.iter().zip(&sw.branches) {
                        self.p.mark(label);
                        self.block(arm, loops)?;
                        self.p.jump(end);
                    }
                    self.p.mark(end);
                }
                _ => return Err("unsupported stream effect".into()),
            }
        }
        Ok(())
    }
}

pub(super) fn compile(source: &l::Source, out: &str, names: &[String]) -> Result<()> {
    if names.is_empty() {
        return Err("expected stream exports".into());
    }
    let mut p = Program {
        src: &source.translated,
        table: None,
        data: vec![],
        slices: BTreeMap::new(),
        layouts: BTreeMap::new(),
        active: BTreeSet::new(),
        slots: 2,
        labels: 0,
        pool: BTreeMap::new(),
        code: vec![],
        draft: Some(shared::Draft::default()),
        exports: vec![],
    };
    for name in names {
        let mut decls = p.src.fun_decls.iter().flatten().filter(|d| {
            d.item_meta.is_local
                && d.src == "Normal"
                && d.item_meta.attr_info.public
                && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
        });
        let id = decls.next().ok_or("missing stream export")?.def_id;
        if decls.next().is_some() || p.exports.iter().any(|(n, _)| n == name) {
            return Err("duplicate export".into());
        }
        let f = p.function(id)?;
        if f.args.first().map(|p| p.0) != Some(Slice)
            || f.args[1..].iter().any(|(t, _)| !matches!(t, Word | Flag))
            || (f.fields.is_empty() && !matches!(f.result, Word | Flag))
        {
            return Err("expected (&[u8], scalars...) -> scalar or record".into());
        }
        p.exports.push((name.clone(), f));
    }
    if p.layouts.len() > 256 {
        return Err("call stack limit".into());
    }
    let draft = p.draft.take().expect("building validated bodies");
    let module = draft
        .validate(&p.pool)?
        .optimize(&p.pool, "--streams-merge")?;
    let mut module = module.factor(&mut p, true)?;
    module.plan_results(true);
    module.build(&mut p, out)?;
    encode::write(p, out)
}
