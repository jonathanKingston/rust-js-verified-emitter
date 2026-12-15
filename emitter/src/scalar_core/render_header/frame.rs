use super::*;
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Frame<'s> {
    pub(super) raw: &'s Value,
    pub(super) root: &'s [Value],
    pub(super) bound: u64,
    locals: BTreeMap<l::Id, &'s Value>,
    releases: BTreeSet<l::Id>,
}

pub(super) struct Steps<'s>(std::vec::IntoIter<&'s Value>);

pub(super) struct Call<'s> {
    pub(super) site: l::Id,
    pub(super) target: l::Id,
    pub(super) out: &'s Value,
    pub(super) unwind: &'s Value,
}

pub(super) fn args(regions: Value) -> Value {
    json!({"regions":regions,"types":[],"const_generics":[],"trait_refs":[]})
}

pub(super) fn rows(block: &Value) -> Result<&[Value]> {
    block["statements"]
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| SHAPE.into())
}

fn bookkeeping(kind: &Value) -> bool {
    kind.get("StorageLive").is_some()
        || kind.get("StorageDead").is_some()
        || kind.get("Borrowck").is_some()
}

fn shape<T>(value: Option<T>) -> Result<T> {
    value.ok_or_else(|| SHAPE.into())
}

pub(super) fn id(value: &Value) -> Result<l::Id> {
    shape(value.as_u64().and_then(|number| number.try_into().ok()))
}

pub(super) fn nominal(ty: &Value) -> Result<l::Id> {
    id(&ty["Untagged"]["Adt"]["id"])
}

pub(super) fn local(place: &Value) -> Result<l::Id> {
    id(&place["kind"]["Local"])
}

pub(super) fn move_(place: &Value) -> Value {
    json!({"Move":place})
}

pub(super) fn u32_value(number: u32) -> Value {
    json!({"Const":{"Untagged":{
        "ty":u32_ty(),"kind":{"Integer":{"Unsigned":["U32",number.to_string()]}}
    }}})
}

pub(super) fn bool_value(value: bool) -> Value {
    json!({"Const":{"Untagged":{"ty":bool_ty(),"kind":{"Bool":value}}}})
}

pub(super) fn u32_ty() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}

pub(super) fn bool_ty() -> Value {
    json!({"Untagged":{"Scalar":"Bool"}})
}

pub(super) fn project(base: &Value, projection: Value, ty: &Value) -> Value {
    json!({"kind":{"Projection":[base,projection]},"ty":ty})
}

pub(super) fn field(base: &Value, index: usize, ty: &Value) -> Value {
    project(base, json!({"Field":[null,index]}), ty)
}

pub(super) fn body_region(region: &Value, bound: u64) -> bool {
    region["Body"]
        .as_u64()
        .is_some_and(|index| index < bound && *region == json!({"Body":index}))
}

impl<'s> Frame<'s> {
    pub(super) fn new(
        declaration: &'s l::Declaration,
        inputs: usize,
        regions: usize,
    ) -> Result<Self> {
        require(declaration.src == "Normal")?;
        Self::build(declaration, inputs, regions, false)
    }

    pub(super) fn method(
        declaration: &'s l::Declaration,
        inputs: usize,
        regions: usize,
        owner: &Value,
        mutable: bool,
    ) -> Result<Self> {
        let binder = json!({"Impl":{"Ty":{"params":{"regions":[],"types":[],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]},"skip_binder":owner,"kind":"InherentImplBlock"}}});
        require(
            declaration.src == json!({"InherentImpl":{"self_ty":owner}})
                && matches!(declaration.item_meta.name.as_slice(),[..,l::PathPart::Other(block),_] if *block==binder),
        )?;
        Self::build(declaration, inputs, regions, mutable)
    }

    fn build(
        declaration: &'s l::Declaration,
        inputs: usize,
        regions: usize,
        mutable: bool,
    ) -> Result<Self> {
        let raw = shape(declaration.body.get("Structured"))?;
        let bound = shape(raw["bound_body_regions"].as_u64())?;
        let root = rows(&raw["body"])?;
        let mut locals = BTreeMap::new();
        for row in shape(raw["locals"]["locals"].as_array())? {
            require(locals.insert(id(&row["index"])?, &row["ty"]).is_none())?;
        }
        let formals: Vec<_> = (0..regions)
            .map(|index| {
                json!({
                    "index":index,"name":null,"variance":"Covariant",
                    "mutability":"Unknown","late_bound":true
                })
            })
            .collect();
        let formals = json!({"regions":formals,"types":[],"const_generics":[],
            "trait_clauses":[],"outlives":[],"trait_type_constraints":[]});
        let frame = Self {
            raw,
            root,
            bound,
            locals,
            releases: BTreeSet::new(),
        };
        require(
            declaration.item_meta.is_local
                && !declaration.item_meta.is_extern
                && declaration.item_meta.opacity == "Transparent"
                && raw["locals"]["arg_count"] == inputs
                && serde_json::to_value(&declaration.generics).ok() == Some(formals),
        )?;
        let signature_inputs = shape(declaration.signature["inputs"].as_array())?;
        require(
            signature_inputs.len() == inputs
                && declaration.signature
                    == json!({"abi":"Rust","is_unsafe":false,"is_variadic":false,
                "inputs":signature_inputs,"output":frame.ty(0)?}),
        )?;
        let mut free = 0;
        for (index, ty) in signature_inputs.iter().enumerate() {
            let local = frame.ty(index + 1)?;
            if let Some([region, inner, access]) = ty
                .pointer("/Untagged/Ref")
                .and_then(Value::as_array)
                .map(Vec::as_slice)
            {
                let mode = if mutable && index == 0 {
                    "Mut"
                } else {
                    "Shared"
                };
                require(*region == json!({"Var":{"Free":free}}) && access == mode)?;
                let local_region = &local["Untagged"]["Ref"][0];
                require(
                    body_region(local_region, bound)
                        && *local == json!({"Untagged":{"Ref":[local_region,inner,mode]}}),
                )?;
                free += 1;
            } else {
                require(ty == local)?;
            }
        }
        require(free == regions)?;
        Ok(frame)
    }

    pub(super) fn ty(&self, id: l::Id) -> Result<&'s Value> {
        shape(self.locals.get(&id).copied())
    }

    pub(super) fn place(&self, id: l::Id) -> Result<Value> {
        Ok(json!({"kind":{"Local":id},"ty":self.ty(id)?}))
    }

    fn check_local(&self, place: &Value) -> Result<()> {
        require(self.place(local(place)?)? == *place)
    }

    pub(super) fn ref_type(&self, ty: &Value, inner: &Value) -> Result<()> {
        let Some([region, referent, access]) = ty
            .pointer("/Untagged/Ref")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
        else {
            return Err(SHAPE.into());
        };
        require(body_region(region, self.bound) && referent == inner && access == "Shared")
    }

    pub(super) fn assign(&self, row: &'s Value) -> Result<(&'s Value, &'s Value)> {
        let [dest, value] = shape(row["kind"]["Assign"].as_array().map(Vec::as_slice))? else {
            return Err(SHAPE.into());
        };
        self.check_local(dest)?;
        Ok((dest, value))
    }

    pub(super) fn use_(&self, row: &'s Value, operand: Value, ty: &Value) -> Result<&'s Value> {
        let (dest, value) = self.assign(row)?;
        require(&dest["ty"] == ty && *value == json!({"Use":[operand,"Yes"]}))?;
        Ok(dest)
    }

    pub(super) fn copy(&self, row: &'s Value, source: &Value, proof: &Value) -> Result<&'s Value> {
        self.use_(row, json!({"Copy":[source,proof]}), &source["ty"])
    }

    pub(super) fn eq(&self, row: &'s Value, left: &Value, right: Value) -> Result<&'s Value> {
        self.compare(row, "Eq", left, right)
    }

    pub(super) fn compare(
        &self,
        row: &'s Value,
        op: &str,
        left: &Value,
        right: Value,
    ) -> Result<&'s Value> {
        let (dest, value) = self.assign(row)?;
        require(dest["ty"] == bool_ty() && *value == json!({"BinaryOp":[op,move_(left),right]}))?;
        Ok(dest)
    }

    pub(super) fn reference(&self, row: &'s Value) -> Result<(&'s Value, &'s Value)> {
        let (dest, value) = self.assign(row)?;
        let borrow = shape(value.get("Ref"))?;
        require(borrow["kind"] == "Shared")?;
        self.ref_type(&dest["ty"], &borrow["place"]["ty"])?;
        Ok((dest, borrow))
    }

    pub(super) fn unit_loan(&self, row: &'s Value, source: &Value) -> Result<&'s Value> {
        let (dest, borrow) = self.reference(row)?;
        let typed: l::Borrow = serde_json::from_value(borrow.clone()).map_err(|_| SHAPE)?;
        crate::llbc_storage_plan::validate_unit_metadata(&typed)?;
        require(&borrow["place"] == source)?;
        Ok(dest)
    }

    pub(super) fn text_loan(&self, row: &'s Value, source: &Value) -> Result<&'s Value> {
        let (dest, borrow) = self.reference(row)?;
        let typed: l::Borrow = serde_json::from_value(borrow.clone()).map_err(|_| SHAPE)?;
        promoted_str::reborrow(&typed)?;
        require(borrow["place"]["kind"] == json!({"Projection":[source,"Deref"]}))?;
        Ok(dest)
    }

    pub(super) fn literal(
        &self,
        row: &'s Value,
        records: &RecordContext<'s>,
    ) -> Result<(&'s Value, &'s str)> {
        let (dest, borrow) = self.reference(row)?;
        let typed: l::Borrow = serde_json::from_value(borrow.clone()).map_err(|_| SHAPE)?;
        Ok((dest, promoted_str::literal(&typed, records)?))
    }

    pub(super) fn call(
        &self,
        row: &'s Value,
        arguments: &[Value],
        region_count: usize,
    ) -> Result<Call<'s>> {
        let call = &row["kind"]["Call"];
        let fun = &call["call"]["func"]["Regular"];
        let target = id(&fun["kind"]["Fun"])?;
        let regions = &fun["generics"]["regions"];
        let parameters = shape(regions.as_array())?;
        let unique: BTreeSet<_> = parameters
            .iter()
            .filter_map(|region| region["Body"].as_u64())
            .collect();
        require(
            parameters.len() == region_count
                && unique.len() == region_count
                && parameters
                    .iter()
                    .all(|region| body_region(region, self.bound))
                && *fun == json!({"kind":{"Fun":target},"generics":args(regions.clone())})
                && call["call"]
                    == json!({"func":{"Regular":fun},"args":arguments,"safety":"Inherit"}),
        )?;
        let out = &call["dest"];
        self.check_local(out)?;
        Ok(Call {
            site: id(&row["id"])?,
            target,
            out,
            unwind: &call["on_unwind"],
        })
    }

    pub(super) fn unit_return(&self, steps: &mut Steps<'s>) -> Result<()> {
        let (ret, value) = self.assign(steps.next()?)?;
        let unit = self.ty(0)?;
        require(
            local(ret)? == 0
                && unit["Untagged"]["Adt"]["builtin"] == "Tuple"
                && *value == json!({"Aggregate":[{"Adt":[unit["Untagged"]["Adt"],null,null]},[]]})
                && steps.next()?["kind"] == "Return",
        )?;
        steps.done()
    }

    pub(super) fn end_storage(&self, edge: &Value, slots: &[l::Id], end: &Value) -> Result<()> {
        let (last, prefix) = shape(rows(edge)?.split_last())?;
        require(
            &last["kind"] == end
                && prefix.len() == slots.len()
                && prefix.iter().zip(slots).all(|(row, id)| {
                    self.locals.contains_key(id) && row["kind"] == json!({"StorageDead":id})
                }),
        )
    }
}

pub(super) fn bool_switch<'s>(row: &'s Value, condition: &Value) -> Result<[Steps<'s>; 2]> {
    let switch = &row["kind"]["Switch"];
    require(
        switch["data"]
            == json!({"scrutinee":{"Value":move_(condition)},
        "branches":[[bool_value(false)["Const"],1]],"fallback":0}),
    )?;
    let [yes, no] = shape(switch["branches"].as_array().map(Vec::as_slice))? else {
        return Err(SHAPE.into());
    };
    Ok([Steps::new(rows(yes)?), Steps::new(rows(no)?)])
}

impl<'s> Steps<'s> {
    pub(super) fn new(rows: &'s [Value]) -> Self {
        Self(
            rows.iter()
                .filter(|row| !bookkeeping(&row["kind"]))
                .collect::<Vec<_>>()
                .into_iter(),
        )
    }

    pub(super) fn next(&mut self) -> Result<&'s Value> {
        shape(self.0.next())
    }

    pub(super) fn done(&mut self) -> Result<()> {
        require(self.0.next().is_none())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Scope {
    live: BTreeSet<l::Id>,
    initialized: BTreeSet<l::Id>,
}

#[derive(Default)]
struct LoopEdges {
    exit: Option<Scope>,
    back: Option<Scope>,
}

impl<'s> Frame<'s> {
    pub(super) fn copy_filter(
        &self,
        row: &'s Value,
        source: &Value,
        enums: &mut Enums,
    ) -> Result<&'s Value> {
        let (dest, value) = self.assign(row)?;
        let witness = &value["Use"][0]["Copy"][1];
        let parsed: l::Untagged<l::Type> =
            serde_json::from_value(source["ty"].clone()).map_err(|_| SHAPE)?;
        require(enums.require_copy_operand(parsed.get(), witness)? == nominal(&source["ty"])?)?;
        self.copy(row, source, witness)?;
        Ok(dest)
    }

    /// Called only after checking the normal release and all its unwind
    /// edges. The ordinary frame and loop still admit no normal drops.
    pub(super) fn check_released_scope(mut self, arguments: usize, slots: &[&Value]) -> Result<()> {
        for slot in slots {
            let id = local(slot)?;
            require(id > arguments && self.releases.insert(id))?;
        }
        self.check_scope(self.root, arguments, &[])
    }
    pub(super) fn check_scope(
        &self,
        rows: &[Value],
        arguments: usize,
        overwrite: &[l::Id],
    ) -> Result<()> {
        let live: BTreeSet<_> = (1..=arguments).collect();
        let scope = Scope {
            initialized: live.clone(),
            live,
        };
        check_statement_ids(rows, &mut BTreeSet::new())?;
        self.walk_scope(rows, scope, overwrite, None)?;
        Ok(())
    }

    pub(super) fn check_single_loop(
        &self,
        selected: &Value,
        arguments: usize,
        updated: l::Id,
    ) -> Result<()> {
        let position = self
            .root
            .iter()
            .position(|row| std::ptr::eq(row, selected))
            .ok_or(SHAPE)?;
        let live: BTreeSet<_> = (1..=arguments).collect();
        let scope = Scope {
            initialized: live.clone(),
            live,
        };
        check_statement_ids(self.root, &mut BTreeSet::new())?;
        let entry = self
            .walk_scope(&self.root[..position], scope, &[], None)?
            .ok_or(SHAPE)?;
        let mut edges = LoopEdges::default();
        require(
            entry.initialized.contains(&updated)
                && self
                    .walk_scope(
                        rows(&selected["kind"]["Loop"])?,
                        entry.clone(),
                        &[updated],
                        Some(&mut edges),
                    )?
                    .is_none()
                && edges.back.as_ref() == Some(&entry)
                && edges.exit.as_ref() == Some(&entry),
        )?;
        require(
            self.walk_scope(&self.root[position + 1..], entry, &[], None)?
                .is_none(),
        )
    }

    fn walk_scope(
        &self,
        rows: &[Value],
        mut scope: Scope,
        overwrite: &[l::Id],
        mut edges: Option<&mut LoopEdges>,
    ) -> Result<Option<Scope>> {
        for (index, row) in rows.iter().enumerate() {
            let kind = &row["kind"];
            if let Some(open) = kind.get("StorageLive") {
                let open = id(open)?;
                self.ty(open)?;
                require(scope.live.insert(open))?;
            } else if let Some(close) = kind.get("StorageDead") {
                let close = id(close)?;
                self.ty(close)?;
                scope.live.remove(&close);
                scope.initialized.remove(&close);
            } else if kind.get("Assign").is_some() {
                let (dest, value) = self.assign(row)?;
                self.check_reads(value, &scope)?;
                self.initialize(&mut scope, dest, overwrite)?;
            } else if let Some(call) = kind.get("Call") {
                self.check_reads(&call["call"], &scope)?;
                for row in self::rows(&call["on_unwind"])? {
                    if let Some(drop) = row["kind"].get("Drop") {
                        self.check_reads(&drop["place"], &scope)?;
                    }
                }
                self.initialize(&mut scope, &call["dest"], overwrite)?;
            } else if let Some(drop) = kind.get("Drop") {
                let id = local(&drop["place"])?;
                require(self.releases.contains(&id))?;
                self.check_reads(&drop["place"], &scope)?;
                scope.initialized.remove(&id);
            } else if let Some(switch) = kind.get("Switch") {
                self.check_reads(&switch["data"], &scope)?;
                let mut joined = None;
                for arm in shape(switch["branches"].as_array())? {
                    if let Some(arm) = self.walk_scope(
                        self::rows(arm)?,
                        scope.clone(),
                        overwrite,
                        edges.as_deref_mut(),
                    )? {
                        require(joined.as_ref().is_none_or(|prior| prior == &arm))?;
                        joined = Some(arm);
                    }
                }
                let Some(current) = joined else {
                    require(index + 1 == rows.len())?;
                    return Ok(None);
                };
                scope = current;
            } else if let Some(observed) = kind.pointer("/Borrowck/FakeRead") {
                self.check_reads(observed, &scope)?;
            } else if let Some(mentioned) = kind.get("PlaceMention") {
                self.check_reads(mentioned, &scope)?;
            } else if kind == &json!({"Break":0}) || kind == &json!({"Continue":0}) {
                let edges = edges.as_deref_mut().ok_or(SHAPE)?;
                let target = if kind.get("Break").is_some() {
                    &mut edges.exit
                } else {
                    &mut edges.back
                };
                require(index + 1 == rows.len() && target.replace(scope).is_none())?;
                return Ok(None);
            } else if kind == "Return" || kind.get("Panic").is_some() {
                require(index + 1 == rows.len())?;
                if kind == "Return" {
                    require(scope.initialized.contains(&0))?;
                } else {
                    self.check_reads(&kind["Panic"]["call"], &scope)?;
                }
                return Ok(None);
            } else {
                return Err(SHAPE.into());
            }
        }
        Ok(Some(scope))
    }

    fn initialize(&self, scope: &mut Scope, dest: &Value, overwrite: &[l::Id]) -> Result<()> {
        self.check_local(dest)?;
        let id = local(dest)?;
        require(
            scope.live.contains(&id) && (scope.initialized.insert(id) || overwrite.contains(&id)),
        )
    }

    fn check_reads(&self, value: &Value, scope: &Scope) -> Result<()> {
        if let Some(local) = value.pointer("/kind/Local") {
            self.check_local(value)?;
            require(scope.initialized.contains(&id(local)?))?;
        }
        match value {
            Value::Object(fields) => fields.values().try_for_each(|v| self.check_reads(v, scope)),
            Value::Array(elements) => elements.iter().try_for_each(|v| self.check_reads(v, scope)),
            _ => Ok(()),
        }
    }
}

fn check_statement_ids(rows: &[Value], seen: &mut BTreeSet<l::Id>) -> Result<()> {
    for row in rows {
        require(seen.insert(id(&row["id"])?))?;
        let kind = &row["kind"];
        if let Some(loop_) = kind.get("Loop") {
            check_statement_ids(self::rows(loop_)?, seen)?;
        }
        if let Some(branches) = kind.pointer("/Switch/branches").and_then(Value::as_array) {
            for block in branches {
                check_statement_ids(self::rows(block)?, seen)?;
            }
        }
    }
    Ok(())
}
