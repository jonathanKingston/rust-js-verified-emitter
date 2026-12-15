//! Immutable local u32 arrays. Keep scalar expressions and branches in the
//! ordinary lowerer. The only collapsed statements are the private loan,
//! standard Index call and immediate copy through its result.
use super::{
    Env, Lower, Result, byte_slices, c, l, local_place_occurrences, readonly_host_leaf, vectors,
};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

const BIND: &str = "local array requires a unique immutable checked u32 binding";
const READ: &str = "local array requires a standard immediate shared index and copy";
const CLOSED: &str = "local array or loan escapes its checked uses";
const WORD: c::Type = c::Type::UInt(c::UInt::U32);

fn uint(width: &str) -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":width}}}})
}
fn constant(width: &str, n: usize) -> Value {
    json!({"Untagged":{"kind":{"Integer":{"Unsigned":[width,n.to_string()]}},"ty":uint(width)}})
}
fn local(id: usize, ty: &Value) -> Value {
    json!({"kind":{"Local":id},"ty":ty})
}
fn slot(place: &Value) -> Result<usize> {
    place["kind"]["Local"]
        .as_u64()
        .and_then(|v| usize::try_from(v).ok())
        .ok_or_else(|| READ.into())
}

#[derive(Clone, Copy)]
enum Action {
    Bind(usize),
    Check(usize),
    Marker,
    Read { array: usize, index: usize },
}

#[derive(Default)]
pub(crate) struct Plan<'a> {
    pub(super) locals: BTreeMap<usize, c::Type>,
    // Pointers identify statements in the same immutably borrowed body.
    // Never dereference a raw pointer or reuse a plan on another body.
    sites: BTreeMap<*const l::Statement, (&'a l::Statement, Action)>,
}

impl<'a> Plan<'a> {
    fn mark(&mut self, statement: &'a l::Statement, action: Action) -> Result<()> {
        if self.sites.insert(statement, (statement, action)).is_some() {
            return Err(READ.into());
        }
        Ok(())
    }
    pub(super) fn contains(&self, statement: &l::Statement) -> bool {
        self.sites.contains_key(&std::ptr::from_ref(statement))
    }
}

struct Checker<'s, 'a> {
    source: &'s l::Source,
    entries: &'s byte_slices::Intrinsics,
    locals: &'s [Value],
    ids: BTreeSet<u64>,
    uses: BTreeMap<usize, usize>,
    // Unnamed array temporaries have no binding FakeRead. Exactly one
    // checked read and end of storage must consume each in its block.
    temporary: BTreeSet<usize>,
    plan: Plan<'a>,
}

impl<'a> Checker<'_, 'a> {
    fn unique(&mut self, raw: &Value) -> Result<()> {
        if !self.ids.insert(raw["id"].as_u64().ok_or(READ)?) {
            return Err(READ.into());
        }
        Ok(())
    }
    fn reserve(&mut self, id: usize, ty: &Value, core: c::Type, mutable: bool) -> Result<()> {
        let var = self.locals.get(id).ok_or(BIND)?;
        if var["ty"] != *ty
            || var["mutable"] != mutable
            || self.plan.locals.insert(id, core).is_some()
        {
            return Err(BIND.into());
        }
        self.uses.insert(id, 2);
        Ok(())
    }
    fn bind(&mut self, statements: &'a [l::Statement], rows: &[Value]) -> Result<()> {
        let assign = &rows[0]["kind"]["Assign"];
        let id = slot(&assign[0])?;
        let operands = assign[1]["Aggregate"][1].as_array().ok_or(BIND)?;
        let len = operands.len();
        if !(1..=256).contains(&len) {
            return Err(BIND.into());
        }
        let word = uint("U32");
        let kind = json!({"Array":[word,constant("Usize",len),null]});
        let ty = json!({"Untagged":kind});
        let place = local(id, &ty);
        let mut moved = Vec::new();
        if rows[0]["kind"] != json!({"Assign":[place,{"Aggregate":[kind,operands]}]}) {
            return Err(BIND.into());
        }
        for operand in operands {
            if let Some(number) = operand
                .pointer("/Const/Untagged/kind/Integer/Unsigned/1")
                .and_then(Value::as_str)
            {
                let n = number.parse::<u32>().map_err(|_| BIND)?;
                if *operand != json!({"Const":constant("U32",n as usize)}) {
                    return Err(BIND.into());
                }
            } else {
                let from = slot(&operand["Move"])?;
                if *operand != json!({"Move":local(from,&word)})
                    || moved.contains(&from)
                    || self
                        .locals
                        .get(from)
                        .is_none_or(|v| v["ty"] != word || v["mutable"] != true)
                {
                    return Err(BIND.into());
                }
                moved.push(from);
            }
        }
        // Charon ends constructor temporaries in reverse order. Keep all
        // their StorageDead actions in scalar lowering to reject stale reads.
        for (i, temp) in moved.iter().rev().enumerate() {
            if rows.get(i + 1).ok_or(BIND)?["kind"] != json!({"StorageDead":temp}) {
                return Err(BIND.into());
            }
        }
        let next = 1 + moved.len();
        let temporary = self.locals.get(id).ok_or(BIND)?["mutable"] == true;
        if temporary {
            if moved.is_empty() || !self.temporary.insert(id) {
                return Err(BIND.into());
            }
        } else if rows.get(next).ok_or(BIND)?["kind"] != json!({"Borrowck":{"FakeRead":place}}) {
            return Err(BIND.into());
        }
        self.reserve(
            id,
            &ty,
            c::Type::Array {
                element: c::UInt::U32,
                length: len as u64,
            },
            temporary,
        )?;
        self.plan.mark(&statements[0], Action::Bind(id))?;
        if temporary {
            // Only the initializer has mentioned this slot. The shared
            // receiver and its FakeRead are accounted for by read().
            self.uses.insert(id, 1);
            Ok(())
        } else {
            self.plan.mark(&statements[next], Action::Check(id))
        }
    }
    fn read(&mut self, statements: &'a [l::Statement], rows: &[Value]) -> Result<()> {
        let [fake, _, take, _, invoke, copy] = rows else {
            return Err(READ.into());
        };
        let word = uint("U32");
        let size = uint("Usize");
        let array = slot(&fake["kind"]["Borrowck"]["FakeRead"])?;
        let Some(c::Type::Array { length, .. }) = self.plan.locals.get(&array) else {
            return Err(READ.into());
        };
        let array_ty = &self.locals[array]["ty"];
        let borrow = |t: &Value| json!({"Untagged":{"Ref":["Erased",t,"Shared"]}});
        let receiver = slot(&take["kind"]["Assign"][0])?;
        let call = &invoke["kind"]["Call"];
        let index = slot(&call["call"]["args"][1]["Copy"][0])?;
        let result = slot(&call["dest"])?;
        let destination = slot(&copy["kind"]["Assign"][0])?;
        let unit = &take["kind"]["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["ty"];
        if self.locals.get(index).is_none_or(|v| v["ty"] != size)
            || self.locals.get(destination).is_none_or(|v| v["ty"] != word)
            || !vectors::external_remove::canonical_unit(self.source, unit)
        {
            return Err(READ.into());
        }
        let target = vectors::index::fixed_array::target(
            self.source,
            self.entries,
            &word,
            &constant("Usize", *length as usize),
        )?;
        let copy_size = readonly_host_leaf::copy_usize(self.source)?;
        let copy_word = readonly_host_leaf::copy_u32(self.source)?;
        let unwind = &call["on_unwind"];
        let [abort] = unwind["statements"].as_array().ok_or(READ)?.as_slice() else {
            return Err(READ.into());
        };
        self.unique(abort)?;
        if abort["kind"] != "UndefinedBehavior" {
            return Err(READ.into());
        }
        let source = local(array, array_ty);
        let loan = local(receiver, &borrow(array_ty));
        let item = local(result, &borrow(&word));
        let deref = json!({"kind":{"Projection":[item,"Deref"]},"ty":word});
        let expected = [
            json!({"Borrowck":{"FakeRead":source}}),
            json!({"StorageLive":receiver}),
            json!({"Assign":[loan,{"Ref":{"place":source,"kind":"Shared","ptr_metadata":{"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":unit}}}}}]}),
            json!({"StorageLive":result}),
            json!({"Call":{"call":{"func":target,"args":[{"Move":loan},{"Copy":[local(index,&size),copy_size]}],"safety":"Inherit"},"dest":item,"on_unwind":unwind}}),
            json!({"Assign":[local(destination,&word),{"Use":[{"Copy":[deref,copy_word]},"Yes"]}]}),
        ];
        if !rows.iter().map(|row| &row["kind"]).eq(expected.iter()) {
            return Err(READ.into());
        }
        self.reserve(receiver, &borrow(array_ty), c::Type::Unit, true)?;
        self.reserve(result, &borrow(&word), c::Type::Unit, true)?;
        *self.uses.get_mut(&array).ok_or(READ)? += 2;
        self.plan.mark(&statements[0], Action::Check(array))?;
        self.plan.mark(&statements[2], Action::Marker)?;
        self.plan.mark(&statements[4], Action::Marker)?;
        self.plan
            .mark(&statements[5], Action::Read { array, index })
    }
    fn visit(&mut self, block: &'a l::Block, raw: &Value) -> Result<()> {
        let rows = raw["statements"].as_array().ok_or(READ)?;
        let stmts = &block.statements;
        if rows.len() != stmts.len() {
            return Err(READ.into());
        }
        // An array binding must start in this block, before its initializer.
        // Scalar definite initialization still checks every selected path.
        let mut live = BTreeSet::new();
        let mut pending = BTreeSet::new();
        for (i, statement) in stmts.iter().enumerate() {
            self.unique(&rows[i])?;
            match &statement.kind {
                l::StatementKind::StorageLive(id) => {
                    if self.temporary.contains(id) || !live.insert(*id) {
                        return Err(CLOSED.into());
                    }
                }
                l::StatementKind::StorageDead(id) => {
                    if self.temporary.contains(id)
                        && (!pending.remove(id) || self.uses.get(id) != Some(&3))
                    {
                        return Err(CLOSED.into());
                    }
                    live.remove(id);
                }
                l::StatementKind::Assign(_, l::Rvalue::Aggregate(l::Aggregate::Array(..), _)) => {
                    let id = slot(&rows[i]["kind"]["Assign"][0])?;
                    if !live.contains(&id) {
                        return Err(BIND.into());
                    }
                    self.bind(&stmts[i..], &rows[i..])?;
                    if self.temporary.contains(&id) {
                        pending.insert(id);
                    }
                }
                l::StatementKind::Call(_) => {
                    let start = i.checked_sub(4).ok_or(READ)?;
                    let id = slot(&rows[start]["kind"]["Borrowck"]["FakeRead"])?;
                    if self.temporary.contains(&id) && !pending.contains(&id) {
                        return Err(CLOSED.into());
                    }
                    self.read(stmts.get(start..i + 2).ok_or(READ)?, &rows[start..i + 2])?;
                }
                l::StatementKind::Switch(switch) => {
                    for (j, branch) in switch.branches.iter().enumerate() {
                        self.visit(branch, &rows[i]["kind"]["Switch"]["branches"][j])?;
                    }
                }
                l::StatementKind::Assign(..)
                | l::StatementKind::Borrowck(_)
                | l::StatementKind::Return => {}
                _ => return Err(CLOSED.into()),
            }
        }
        if !pending.is_empty() {
            return Err(CLOSED.into());
        }
        Ok(())
    }
}

pub(super) fn check<'a>(
    source: &l::Source,
    entries: &byte_slices::Intrinsics,
    body: &'a l::StructuredBody,
    raw: &Value,
) -> Result<Plan<'a>> {
    let locals = raw["locals"]["locals"].as_array().ok_or(BIND)?;
    let mut checker = Checker {
        source,
        entries,
        locals,
        ids: BTreeSet::new(),
        uses: BTreeMap::new(),
        temporary: BTreeSet::new(),
        plan: Plan::default(),
    };
    checker.visit(&body.body, &raw["body"])?;
    if !checker.temporary.is_empty() {
        let word = readonly_host_leaf::copy_u32(source)?;
        let size = readonly_host_leaf::copy_usize(source)?;
        readonly_host_leaf::check_copies(raw, |place, proof| {
            let ty = &place["ty"];
            if (ty == &uint("U32") && *proof == word)
                || (ty == &uint("Usize") && *proof == size)
                || (ty == &json!({"Untagged":{"Scalar":"Bool"}})
                    && *proof == readonly_host_leaf::copy_bool(source)?)
            {
                Ok(())
            } else {
                Err("temporary array requires the original primitive Copy witness".into())
            }
        })?;
    }
    for (i, var) in locals.iter().enumerate() {
        if var["index"] != i
            || var["borrowck_constraints"] != json!([])
            || var.get("drop_flag_for") != Some(&Value::Null)
        {
            return Err(BIND.into());
        }
        if let Some(n) = checker.uses.get(&i) {
            if i <= body.locals.arg_count || local_place_occurrences(raw, i) != *n {
                return Err(CLOSED.into());
            }
        } else if ![
            uint("U32"),
            uint("Usize"),
            json!({"Untagged":{"Scalar":"Bool"}}),
        ]
        .contains(&var["ty"])
        {
            return Err(CLOSED.into());
        }
    }
    Ok(checker.plan)
}

impl Lower<'_> {
    pub(super) fn array_effect(
        &mut self,
        s: &l::Statement,
        env: &mut Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<bool> {
        let Some(&(_, action)) = self.arrays.sites.get(&std::ptr::from_ref(s)) else {
            return Ok(false);
        };
        match action {
            Action::Bind(id) => {
                let l::StatementKind::Assign(_, l::Rvalue::Aggregate(_, operands)) = &s.kind else {
                    return Err(BIND.into());
                };
                let mut values = Vec::new();
                for operand in operands {
                    let (value, ty) = self.operand(operand, env, out)?;
                    if ty != WORD {
                        return Err(BIND.into());
                    }
                    values.push(value);
                }
                let value = self.push(
                    c::Operation::Array {
                        element: c::UInt::U32,
                        values,
                    },
                    out,
                );
                env.insert(id, (value, self.arrays.locals[&id]));
            }
            Action::Check(array) => {
                if !env.contains_key(&array) {
                    return Err(CLOSED.into());
                }
            }
            Action::Marker => {}
            Action::Read { array, index } => {
                let l::StatementKind::Assign(dest, _) = &s.kind else {
                    return Err(READ.into());
                };
                let array = env.get(&array).ok_or(CLOSED)?.0;
                let (index, c::Type::UInt(c::UInt::Usize)) = *env.get(&index).ok_or(READ)? else {
                    return Err(READ.into());
                };
                let value = self.push(c::Operation::ArrayGet { array, index }, out);
                self.write_place(dest, value, WORD, env, out)?;
            }
        }
        Ok(true)
    }
}
