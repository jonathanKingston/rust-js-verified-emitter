//! Bind literal-pattern calls and their private Option projections to this
//! deserialization. No source function or record receives a borrowed ABI.
use super::*;
mod additional;
mod origin;
use crate::scalar_core::{RecordContext, c, local_place_occurrences, optional_records};
pub(crate) use origin::Origin;
use std::{collections::BTreeSet, ptr};

#[derive(Default)]
pub(crate) struct Plan {
    origins: BTreeMap<*const l::CallStatement, Origin>,
    calls: BTreeMap<*const l::CallStatement, Method>,
    subjects: BTreeMap<l::Id, Subject>,
    copies: BTreeMap<*const l::Operand, (l::Id, Option<usize>)>,
}
struct Subject {
    payload: l::Id,
    method: Option<l::Id>,
    split: bool,
    reads: usize,
}
impl Plan {
    pub(crate) fn build(
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
    ) -> Result<Self> {
        let mut plan = Self::default();
        if records.owned_text.patterns.is_empty() {
            return Ok(plan);
        }
        let raw = &raw["Structured"];
        let sites = Sites {
            raw,
            bound: raw["bound_body_regions"].as_u64().unwrap_or_default(),
            records,
            count: body.locals.locals.len(),
            args: body.locals.arg_count,
        };
        sites.walk(&body.body, &raw["body"], &mut plan, 0)?;
        if !plan.is_empty() {
            let identity = records
                .owned_text
                .patterns
                .values()
                .find_map(|t| t.as_ref().ok())
                .ok_or(FLOW)?;
            sites.additional(&body.body, &raw["body"], &mut plan, identity)?;
        }
        if !plan.subjects.is_empty() {
            // Synthetic payload slots never coincide with a source local.
            if !body
                .locals
                .locals
                .iter()
                .enumerate()
                .all(|(n, x)| x.index == n)
                || !valid_indices(&raw["body"], sites.count)
            {
                return Err(FLOW.into());
            }
            for (&id, subject) in &plan.subjects {
                if local_place_occurrences(&raw["body"], id) != 2 + subject.reads {
                    return Err(FLOW.into());
                }
            }
        }
        Ok(plan)
    }
    pub(crate) fn method(&self, call: &l::CallStatement) -> Option<Method> {
        self.calls.get(&ptr::from_ref(call)).copied()
    }
    pub(crate) fn locals(&self) -> BTreeSet<l::Id> {
        self.subjects.keys().copied().collect()
    }
    pub(crate) fn is_empty(&self) -> bool {
        self.calls.is_empty()
    }
    pub(in crate::scalar_core) fn field_owner(&self, owner: l::Id) -> bool {
        self.origins
            .values()
            .any(|o| o.owner == owner && o.field.is_some())
    }
    pub(in crate::scalar_core) fn has_fields(&self) -> bool {
        self.origins.values().any(|o| o.field.is_some())
    }
    pub(crate) fn split(&self) -> bool {
        self.subjects.values().any(|s| s.split)
    }
    pub(crate) fn payload(&self, id: l::Id) -> Option<l::Id> {
        self.subjects.get(&id).map(|s| s.payload)
    }
    pub(crate) fn projection(&self, o: &l::Operand) -> Option<(l::Id, Option<usize>)> {
        self.copies.get(&ptr::from_ref(o)).copied()
    }
    pub(crate) fn ty(&self, id: l::Id, pair: Option<c::RecordId>) -> Result<Option<c::Type>> {
        self.subjects
            .get(&id)
            .map(|s| {
                if s.method.is_none() {
                    Ok(c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)))
                } else if s.split {
                    Ok(c::Type::OptionalRecord(pair.ok_or(FLOW)?))
                } else {
                    Ok(c::Type::Option(c::OptionPayload::Str))
                }
            })
            .transpose()
    }
    pub(crate) fn bind(&self, locals: &mut BTreeMap<l::Id, c::Type>) -> Result<()> {
        for (&id, subject) in &self.subjects {
            let ty = match locals.get(&id) {
                Some(c::Type::OptionalRecord(pair)) => c::Type::Record(*pair),
                Some(c::Type::Option(payload)) => payload.ty(),
                _ => return Err(FLOW.into()),
            };
            if locals.insert(subject.payload, ty).is_some() {
                return Err(FLOW.into());
            }
        }
        Ok(())
    }
}
fn valid_indices(v: &Value, count: usize) -> bool {
    match v {
        Value::Array(a) => a.iter().all(|x| valid_indices(x, count)),
        Value::Object(o) => o.iter().all(|(k, x)| {
            if matches!(k.as_str(), "Local" | "StorageLive" | "StorageDead") {
                x.as_u64().is_some_and(|i| i < count as u64)
            } else {
                valid_indices(x, count)
            }
        }),
        _ => true,
    }
}
struct Sites<'a, 'source> {
    raw: &'a Value,
    bound: u64,
    records: &'a RecordContext<'source>,
    count: usize,
    args: usize,
}
impl Sites<'_, '_> {
    fn local(&self, p: &Value) -> Result<usize> {
        let id = usize::try_from(p["kind"]["Local"].as_u64().ok_or(CALL)?).map_err(|_| CALL)?;
        if id >= self.count
            || *p != json!({"kind":{"Local":id},"ty":self.raw["locals"]["locals"][id]["ty"]})
        {
            return Err(CALL.into());
        }
        Ok(id)
    }
    fn view(&self, ty: &Value) -> bool {
        let region = &ty["Untagged"]["Ref"][0];
        wire_views::body_region(region, self.bound)
            && self
                .records
                .owned_text
                .str_view
                .is_some_and(|id| *ty == shared(region, &adt(id, Some("Str"))))
    }
    fn pair(&self, ty: &Value) -> bool {
        let fields = &ty["Untagged"]["Adt"]["generics"]["types"];
        let Some(id) = self.records.owned_text.view_unit else {
            return false;
        };
        let mut shape = adt(id, Some("Tuple"));
        shape["Untagged"]["Adt"]["generics"]["types"] = fields.clone();
        shape == *ty
            && matches!(fields.as_array().map(Vec::as_slice),Some([a,b]) if self.view(a)&&self.view(b))
    }
    fn walk(&self, block: &l::Block, raw: &Value, plan: &mut Plan, depth: usize) -> Result<()> {
        if depth > 128 {
            return Err(FLOW.into());
        }
        for (i, s) in block.statements.iter().enumerate() {
            let r = &raw["statements"][i]["kind"];
            match &s.kind {
                l::StatementKind::Loop(body) => self.walk(body, &r["Loop"], plan, depth + 1)?,
                l::StatementKind::Switch(switch) => {
                    for (n, arm) in switch.branches.iter().enumerate() {
                        self.walk(arm, &r["Switch"]["branches"][n], plan, depth + 1)?
                    }
                }
                l::StatementKind::Call(call) => {
                    let l::Function::Regular(reference) = &call.call.func;
                    let l::FunctionKind::Fun(id) = reference.kind;
                    let Some(method) = self.records.owned_text.patterns.get(&id) else {
                        continue;
                    };
                    let target = method.as_ref().map_err(Clone::clone)?;
                    target.check_args(reference, self.bound)?;
                    self.call(call, &r["Call"], target, &block.statements[i + 1..], plan)?;
                }
                l::StatementKind::Assign(_, l::Rvalue::Use(o @ l::Operand::Copy(..), _))
                    if !plan.subjects.is_empty() =>
                {
                    self.copy(o, &r["Assign"], plan)?;
                }
                _ => {}
            }
        }
        Ok(())
    }
    fn call(
        &self,
        call: &l::CallStatement,
        raw: &Value,
        target: &Target,
        rest: &[l::Statement],
        plan: &mut Plan,
    ) -> Result<()> {
        let id = self.local(&raw["dest"])?;
        let ty = &raw["dest"]["ty"];
        let args = &call.call.args;
        let string = adt(self.records.owned_text.string.ok_or(CALL)?, None);
        let n = match target.method {
            Method::Replace => 3,
            Method::New => 0,
            _ => 2,
        };
        if id <= self.args && id != 0 || call.call.safety != "Inherit" || args.len() != n {
            return Err(CALL.into());
        }
        for (i, arg) in args.iter().enumerate() {
            let p = &raw["call"]["args"][i]["Move"];
            if !matches!(arg, l::Operand::Move(_))
                || self.local(p)? == id
                || !(if i == 0 && target.method == Method::Add {
                    p["ty"] == string
                } else {
                    self.view(&p["ty"])
                })
            {
                return Err(CALL.into());
            }
        }
        if matches!(target.method, Method::New | Method::Add | Method::Replace) {
            if *ty != string {
                return Err(CALL.into());
            }
        } else {
            let split = target.method == Method::Split;
            let mut option = adt(self.records.option_declaration.ok_or(FLOW)?.def_id, None);
            let payload = &ty["Untagged"]["Adt"]["generics"]["types"][0];
            option["Untagged"]["Adt"]["generics"]["types"] = json!([payload]);
            if id == 0
                || *ty != option
                || !(if split {
                    self.pair(payload)
                } else {
                    self.view(payload)
                })
            {
                return Err(FLOW.into());
            }
            let Some(l::StatementKind::Switch(s)) = rest
                .iter()
                .map(|s| &s.kind)
                .find(|s| !matches!(s,l::StatementKind::StorageDead(x) if *x!=id))
            else {
                return Err(FLOW.into());
            };
            let l::Scrutinee::Discriminant(place) = &s.data.scrutinee else {
                return Err(FLOW.into());
            };
            let l::Type::Adt(adt) = place.ty.get() else {
                return Err(FLOW.into());
            };
            if !matches!(place.kind,l::PlaceKind::Local(other) if other==id)
                || !matches!(call.dest.ty.get(),l::Type::Adt(a) if a==adt)
            {
                return Err(FLOW.into());
            }
            optional_records::optional_arms(s, adt)?;
            let l::Function::Regular(reference) = &call.call.func;
            let l::FunctionKind::Fun(method) = reference.kind;
            let subject = Subject {
                method: Some(method),
                payload: self.count + id,
                split,
                reads: 0,
            };
            if plan.subjects.insert(id, subject).is_some() {
                return Err(FLOW.into());
            }
        }
        plan.calls.insert(ptr::from_ref(call), target.method);
        Ok(())
    }
    fn copy(&self, o: &l::Operand, assign: &Value, plan: &mut Plan) -> Result<()> {
        let usage = &assign[1]["Use"];
        let copy = &usage[0]["Copy"];
        let source = &copy[0];
        let mut projection = &source["kind"]["Projection"];
        let mut field = None;
        if projection[1]["Field"][0].is_null() && !projection.is_null() {
            field = projection[1]["Field"][1].as_u64().map(|v| v as usize);
            projection = &projection[0]["kind"]["Projection"];
        }
        let Some(id) = projection[0]["kind"]["Local"].as_u64().map(|v| v as usize) else {
            return Ok(());
        };
        let Some(subject) = plan.subjects.get_mut(&id) else {
            return Ok(());
        };
        if self.local(&projection[0])? != id
            || projection[1] != json!({"Field":[1,0]})
            || !self.view(&source["ty"])
            || !self.view(&assign[0]["ty"])
            || usage[1] != "Yes"
            || self.local(&assign[0])? == 0
            || subject.split != field.is_some()
            || field.is_some_and(|i| i > 1 || !self.pair(&source["kind"]["Projection"][0]["ty"]))
        {
            return Err(FLOW.into());
        }
        let target = self
            .records
            .owned_text
            .patterns
            .get(&subject.method.ok_or(FLOW)?)
            .and_then(|x| x.as_ref().ok())
            .ok_or(FLOW)?;
        let proof = &copy[1];
        self.copy_proof(proof, target)?;
        subject.reads += 1;
        plan.copies
            .insert(ptr::from_ref(o), (subject.payload, field));
        Ok(())
    }
}

impl Sites<'_, '_> {
    fn copy_proof(&self, proof: &Value, target: &Target) -> Result<()> {
        let a = &proof["Untagged"]["kind"]["TraitImpl"]["generics"]["regions"][0];
        let b = &proof["Untagged"]["trait_decl_ref"]["generics"]["types"][0]["Untagged"]["Ref"][0];
        let view = adt(target.string, Some("Str"));
        if !wire_views::body_region(a, self.bound)
            || !wire_views::body_region(b, self.bound)
            || *proof
                != tag(
                    json!({"kind":{"TraitImpl":{"id":target.copy.implementation,"generics":arguments(json!([a]),json!([view]))}},
              "trait_decl_ref":reference(target.copy.trait_id,&shared(b,&view))}),
                )
        {
            return Err(FLOW.into());
        }
        Ok(())
    }
}
