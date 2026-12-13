//! Straight-line u32 field updates. Retain the exact order of reads, checked
//! additions and writes. In particular, returning the word just stored still
//! requires a fresh read of the live receiver.
use super::{Effects, Result, U32, c, external_core, host, instruction, l, params, word};
use crate::scalar_core::{dispatch_prefix::nominals, readonly_host_leaf};
use serde_json::{Value, json};
use std::collections::BTreeSet;

const BAD: &str = "expected a closed scalar field update";
const SLOT: &str = "invalid word update storage or value";
const READ: &str = "invalid word update operand or Copy evidence";

enum Op {
    Load(usize),
    Store(usize, usize),
    Literal(u32),
    Add(usize, usize),
    Unit,
}

pub(in crate::llbc_unit) struct Plan {
    pub(super) record: l::Id,
    pub(super) result: c::Type,
    pub(super) owned: bool,
    arity: usize,
    ops: Vec<Op>,
}
impl Plan {
    fn push(&mut self, op: Op) -> usize {
        let id = self.arity + self.ops.len();
        self.ops.push(op);
        id
    }
    pub(super) fn parameters(&self, root: c::Type) -> Vec<c::Type> {
        let mut args = vec![U32; self.arity];
        args[0] = root;
        args
    }
    pub(super) fn lower(&self, record: c::RecordId, effects: &mut Effects<'_>) -> c::Function {
        let root = external_core::drain_root_type(record);
        let args = self.parameters(root);
        let mut instructions = vec![];
        for op in &self.ops {
            let id = self.arity + instructions.len();
            instructions.push(match *op {
                Op::Load(field) => {
                    let read = effects.add(
                        &format!("load_{id}"),
                        c::ExternalEffect::LoadWord { record, field },
                        &[root],
                        U32,
                    );
                    host(id, read, &[0])
                }
                Op::Store(field, value) => {
                    let write = effects.add(
                        &format!("store_{id}"),
                        c::ExternalEffect::WriteDataField { record, field },
                        &[root, U32],
                        c::Type::Unit,
                    );
                    host(id, write, &[0, value])
                }
                Op::Literal(n) => word(id, n),
                Op::Unit => instruction(id, c::Operation::Literal(c::Value::Unit)),
                Op::Add(a, b) => instruction(
                    id,
                    c::Operation::Binary {
                        ty: c::UInt::U32,
                        op: c::Arithmetic::Add,
                        overflow: c::Overflow::Checked,
                        left: c::ValueId(a),
                        right: c::ValueId(b),
                    },
                ),
            });
        }
        let last = c::ValueId(self.arity + instructions.len() - 1);
        c::Function {
            parameters: args.clone(),
            result: self.result,
            blocks: vec![c::Block {
                parameters: params(0, &args),
                instructions,
                terminator: c::Terminator::Return(last),
            }],
        }
    }
}

pub(in crate::llbc_unit) fn candidate(
    source: &l::Source,
    d: &l::Declaration,
    sig: &l::Signature,
) -> bool {
    let [first, rest @ ..] = sig.inputs.as_slice() else {
        return false;
    };
    let arg = match first.get() {
        l::Type::Ref(_, inner, l::Mutability::Mut) => inner.get(),
        owned if d.body["Structured"]["locals"]["locals"][1]["mutable"] == true => owned,
        _ => return false,
    };
    let l::Type::Adt(adt) = arg else { return false };
    let Some(Some(ty)) = source.translated.type_decls.get(adt.id) else {
        return false;
    };
    ty.item_meta.is_local
        && ty.kind["Struct"].as_array().is_some_and(|fields| {
            !fields.is_empty() && fields.iter().all(|f| f["ty"] == raw_word())
        })
        && (rest.is_empty() || matches!(rest,[v] if crate::scalar_core::ty(v.get())==Ok(U32)))
        && matches!(
            crate::scalar_core::ty(sig.output.get()),
            Ok(c::Type::Unit | U32)
        )
}
fn raw_word() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}
fn local(id: usize, ty: &Value) -> Value {
    json!({"kind":{"Local":id},"ty":ty})
}
fn number(v: &Value) -> Result<usize> {
    v.as_u64()
        .and_then(|i| usize::try_from(i).ok())
        .ok_or_else(|| SLOT.to_string())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Slot {
    Unused,
    Live,
    Ready(usize),
    Moved,
    Dead,
}
struct Body {
    receiver: Value,
    fields: usize,
    copy: Value,
    locals: Vec<Slot>,
    plan: Plan,
}

impl Body {
    fn field(&self, place: &Value) -> Result<usize> {
        let i = number(&place["kind"]["Projection"][1]["Field"][1])?;
        if i >= self.fields
            || *place
                != json!({"kind":{"Projection":[self.receiver,{"Field":[null,i]}]},"ty":raw_word()})
        {
            return Err(SLOT.into());
        }
        Ok(i)
    }
    fn ready(&self, place: &Value) -> Result<(usize, usize)> {
        let i = number(&place["kind"]["Local"])?;
        if i < 2 || *place != local(i, &raw_word()) {
            return Err(SLOT.into());
        }
        let Some(Slot::Ready(id)) = self.locals.get(i) else {
            return Err(SLOT.into());
        };
        Ok((i, *id))
    }
    fn operand(&mut self, v: &Value) -> Result<usize> {
        if let Some(place) = v.get("Move") {
            if *v != json!({"Move":place}) {
                return Err(READ.into());
            }
            let (i, id) = self.ready(place)?;
            self.locals[i] = Slot::Moved;
            return Ok(id);
        }
        if let Some(value) = v["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1].as_str() {
            let n = value.parse::<u32>().map_err(|_| READ)?;
            if *v
                != json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32",n.to_string()]}},"ty":raw_word()}}})
            {
                return Err(READ.into());
            }
            return Ok(self.plan.push(Op::Literal(n)));
        }
        let place = &v["Copy"][0];
        if *v != json!({"Copy":[place,self.copy]}) {
            return Err(READ.into());
        }
        if place["kind"].get("Local").is_some() {
            return Ok(self.ready(place)?.1);
        }
        let field = self.field(place)?;
        Ok(self.plan.push(Op::Load(field)))
    }
    fn assign(&mut self, dest: &Value, rhs: &Value) -> Result<()> {
        let value = if let Some(use_) = rhs.get("Use") {
            if *rhs != json!({"Use":[use_[0],"Yes"]}) {
                return Err(READ.into());
            }
            self.operand(&use_[0])?
        } else {
            let op = &rhs["BinaryOp"];
            if *rhs != json!({"BinaryOp":[{"Add":"Panic"},op[1],op[2]]}) {
                return Err(READ.into());
            }
            let left = self.operand(&op[1])?;
            let right = self.operand(&op[2])?;
            self.plan.push(Op::Add(left, right))
        };
        if let Some(id) = dest["kind"].get("Local") {
            let id = number(id)?;
            if id <= self.plan.arity
                || *dest != local(id, &raw_word())
                || self.locals.get(id) != Some(&Slot::Live)
            {
                return Err(SLOT.into());
            }
            self.locals[id] = Slot::Ready(value);
        } else {
            let field = self.field(dest)?;
            self.plan.push(Op::Store(field, value));
        }
        Ok(())
    }
    fn step(&mut self, k: &Value, result: &Value) -> Result<()> {
        if let Some(n) = k.get("StorageDead") {
            let i = number(n)?;
            let Some(slot) = self.locals.get_mut(i) else {
                return Err(SLOT.into());
            };
            if *k != json!({"StorageDead":i})
                || i == 0
                || !matches!(slot, Slot::Moved | Slot::Ready(_))
            {
                return Err(SLOT.into());
            }
            *slot = Slot::Dead;
            return Ok(());
        }
        if self.locals[1] == Slot::Dead || self.locals[0] != Slot::Live {
            return Err(SLOT.into());
        }
        if let Some(n) = k.get("StorageLive") {
            let i = number(n)?;
            if *k != json!({"StorageLive":i}) || self.locals.get(i) != Some(&Slot::Unused) {
                return Err(SLOT.into());
            }
            self.locals[i] = Slot::Live;
            return Ok(());
        }
        if let Some(read) = k["Borrowck"].get("FakeRead") {
            if *k != json!({"Borrowck":{"FakeRead":read}}) {
                return Err(SLOT.into());
            }
            self.ready(read)?;
            return Ok(());
        }
        let dest = &k["Assign"][0];
        let rhs = &k["Assign"][1];
        if *k != json!({"Assign":[dest,rhs]}) {
            return Err(SLOT.into());
        }
        if *dest != local(0, result) {
            return self.assign(dest, rhs);
        }
        if !self.plan.ops.iter().any(|op| matches!(op, Op::Store(..))) {
            return Err(BAD.into());
        }
        let id = if self.plan.result == U32 {
            // No saved scalar can stand for an observation after a setter.
            let operand = &rhs["Use"][0];
            let field = self.field(&operand["Copy"][0])?;
            if *rhs != json!({"Use":[{"Copy":[operand["Copy"][0],self.copy]},"Yes"]}) {
                return Err(READ.into());
            }
            self.plan.push(Op::Load(field))
        } else {
            if *rhs != json!({"Aggregate":[{"Adt":[result["Untagged"]["Adt"],null,null]},[]]}) {
                return Err(BAD.into());
            }
            self.plan.push(Op::Unit)
        };
        self.locals[0] = Slot::Ready(id);
        Ok(())
    }
}

pub(in crate::llbc_unit) fn check(source: &l::Source, d: &l::Declaration) -> Result<Plan> {
    let b = &d.body["Structured"];
    let slots = b["locals"]["locals"].as_array().ok_or(BAD)?;
    let arity = number(&b["locals"]["arg_count"])?;
    if !matches!(arity, 1 | 2)
        || slots.len() <= arity
        || d.body.as_object().is_none_or(|v| v.len() != 1)
        || !std::ptr::eq(nominals::function(source, d.def_id)?, d)
        || !d.item_meta.attr_info.public
        || !nominals::closed_local(d)
        || d.src != "Normal"
        || d.item_meta.name.len() != 2
        || d.item_meta.name[0].ident() != Some(source.translated.crate_name.as_str())
        || !slots.iter().enumerate().all(|(i, v)| {
            v["index"] == i
                && v["borrowck_constraints"] == json!([])
                && v["drop_flag_for"].is_null()
                && (i < 2 || v["ty"] == raw_word())
        })
    {
        return Err(BAD.into());
    }
    let result = &slots[0]["ty"];
    let ty = &slots[1]["ty"];
    let owned = ty["Untagged"].get("Adt").is_some();
    let nominal = if owned { ty } else { &ty["Untagged"]["Ref"][1] };
    let (layout, fields) = nominals::product(source, nominal)?;
    let parameter = if owned {
        ty.clone()
    } else {
        json!({"Untagged":{"Ref":[{"Var":{"Free":0}},nominal,"Mut"]}})
    };
    let word = raw_word();
    let mut args = vec![&parameter];
    if arity == 2 {
        args.push(&word);
    }
    if slots[1]["mutable"] != owned
        || slots[0]["mutable"] != true
        || b["bound_body_regions"] != if owned { 0 } else { 2 }
        || (!owned && *ty != json!({"Untagged":{"Ref":[{"Body":1},nominal,"Mut"]}}))
        || d.signature != nominals::signature(&args, result)
        || serde_json::to_value(&d.generics).ok() != Some(nominals::binders(!owned))
        || fields.is_empty()
        || fields
            .iter()
            .any(|f| f["ty"] != word || f["is_positional"] != false || !f["name"].is_string())
    {
        return Err(BAD.into());
    }
    let output = if *result == word {
        U32
    } else {
        nominals::unit(source, result)?;
        c::Type::Unit
    };
    let arg = local(1, ty);
    let mut body = Body {
        receiver: if owned {
            arg
        } else {
            json!({"kind":{"Projection":[arg,"Deref"]},"ty":nominal})
        },
        plan: Plan {
            record: layout.def_id,
            result: output,
            owned,
            arity,
            ops: vec![],
        },
        fields: fields.len(),
        copy: readonly_host_leaf::copy_u32(source)?,
        locals: vec![Slot::Unused; slots.len()],
    };
    body.locals[0] = Slot::Live;
    body.locals[1] = Slot::Ready(0);
    if arity == 2 {
        body.locals[2] = Slot::Ready(1);
    }
    let steps = b["body"]["statements"].as_array().ok_or(BAD)?;
    let [start, work @ .., end] = steps.as_slice() else {
        return Err(BAD.into());
    };
    let mut seen = BTreeSet::new();
    if start["kind"] != json!({"StorageLive":0})
        || end["kind"] != "Return"
        || !b["body"]["id"].is_u64()
        || !steps
            .iter()
            .all(|s| s["id"].as_u64().is_some_and(|id| seen.insert(id)))
    {
        return Err(BAD.into());
    }
    for step in work {
        body.step(&step["kind"], result)?;
    }
    if !matches!(body.locals[0], Slot::Ready(_))
        || body.locals[1..].iter().any(|s| *s != Slot::Dead)
    {
        return Err(SLOT.into());
    }
    Ok(body.plan)
}
