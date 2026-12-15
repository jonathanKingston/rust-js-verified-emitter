//! A closed straight-line frame. Each source row is consumed once, including
//! local lifetimes, reborrow metadata, and the exceptional successor of calls.
use super::*;

pub(super) fn require(condition: bool, message: &str) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(message.into())
    }
}

pub(super) fn empty() -> Value {
    json!({"regions":[],"types":[],"const_generics":[],"trait_refs":[]})
}
pub(super) fn shared(index: usize, ty: &Value) -> Value {
    json!({"Untagged":{"Ref":[{"Var":{"Free":index}},ty,"Shared"]}})
}
pub(super) fn mutable(ty: &Value) -> Value {
    json!({"Untagged":{"Ref":[{"Var":{"Free":0}},ty,"Mut"]}})
}

fn formals(count: usize) -> Value {
    let regions: Vec<_> = (0..count)
        .map(|index| {
            json!({"index":index,"name":null,
        "variance":"Covariant","mutability":"Unknown","late_bound":true})
        })
        .collect();
    json!({"regions":regions,"types":[],"const_generics":[],"trait_clauses":[],
        "outlives":[],"trait_type_constraints":[]})
}

fn normal(d: &l::Declaration) -> bool {
    d.item_meta.is_local
        && !d.item_meta.is_extern
        && d.item_meta.opacity == "Transparent"
        && d.body.get("Structured").is_some()
        && !d.item_meta.name.iter().any(l::PathPart::closure)
}

pub(super) fn ordinary(
    source: &l::Source,
    target: Id,
    inputs: &[&Value],
    output: &Value,
) -> Result<()> {
    let decl = declaration(source, target)?;
    let count = inputs
        .iter()
        .filter(|input| input["Untagged"].get("Ref").is_some())
        .count();
    require(
        normal(decl)
            && decl.src == "Normal"
            && decl.signature == safe_signature(inputs, output)
            && serde_json::to_value(&decl.generics).ok() == Some(formals(count)),
        CONSUME,
    )
}

pub(super) struct Frame<'s> {
    scope: Scope<'s>,
    body: &'s Value,
    args: usize,
    owner: Option<OwnedCleanup>,
    cursor: usize,
    regions: BTreeSet<Id>,
    allocated: BTreeSet<Id>,
    live: BTreeSet<Id>,
}
impl<'s> Frame<'s> {
    pub(super) fn new(
        d: &'s l::Declaration,
        inputs: &[Value],
        output: &Value,
        method: Option<&Value>,
    ) -> Result<Self> {
        let n = inputs.len();
        let references = inputs
            .iter()
            .filter(|input| input["Untagged"].get("Ref").is_some())
            .count();
        let source_ok = match method {
            None => d.src == "Normal",
            Some(ty) => {
                d.src == json!({"InherentImpl":{"self_ty":ty}})
                    && matches!(d.item_meta.name.as_slice(), [..,l::PathPart::Other(impl_path),method]
                    if method.ident().is_some() && impl_path==&json!({"Impl":{"Ty":{
                        "params":formals(0),"skip_binder":ty,"kind":"InherentImplBlock"}}}))
            }
        };
        require(
            normal(d)
                && source_ok
                && d.signature == safe_signature(&inputs.iter().collect::<Vec<_>>(), output)
                && serde_json::to_value(&d.generics).ok() == Some(formals(references)),
            FIXED,
        )?;
        let scope = Scope::with_args(d, n)?;
        let mut regions = BTreeSet::new();
        for (&i, ty) in &scope.locals {
            if ty["Untagged"].get("Ref").is_some() {
                require(regions.insert(scope.region(ty)?), REGIONS)?;
            }
            if let Some(input) = i.checked_sub(1).and_then(|i| inputs.get(i)) {
                let mut instantiated = input.clone();
                if input["Untagged"].get("Ref").is_some() {
                    instantiated["Untagged"]["Ref"][0] = json!({"Body":scope.region(ty)?});
                }
                require(*ty == &instantiated, REGIONS)?;
            }
        }
        require(
            scope.ty(0)? == output && (1..=n).all(|i| scope.locals.contains_key(&i)),
            FIXED,
        )?;
        let args: BTreeSet<_> = (1..=n).collect();
        let mut f = Self {
            scope,
            body: &d.body["Structured"],
            args: n,
            owner: None,
            cursor: 0,
            regions,
            allocated: args.clone(),
            live: args,
        };
        require(f.live()? == 0, FIXED)?;
        Ok(f)
    }
    pub(super) fn ty(&self, local: Id) -> Result<&'s Value> {
        self.scope.locals.get(&local).copied().ok_or(FIXED.into())
    }
    pub(super) fn place(&self, local: Id) -> Result<Value> {
        require(self.live.contains(&local), FIXED)?;
        self.scope.local(local)
    }
    pub(super) fn moved(&self, local: Id) -> Result<Value> {
        Ok(json!({"Move":self.place(local)?}))
    }
    pub(super) fn deref(&self, local: Id) -> Result<Value> {
        let ty = &self.ty(local)?["Untagged"]["Ref"][1];
        require(!ty.is_null(), REGIONS)?;
        Ok(same_path(self.place(local)?, json!("Deref"), ty))
    }
    pub(super) fn peek(&self) -> Result<&'s Value> {
        Ok(&self.scope.statements.get(self.cursor).ok_or(FIXED)?["kind"])
    }
    pub(super) fn next(&mut self) -> Result<&'s Value> {
        let value = self.peek()?;
        identity(&self.scope.statements[self.cursor])?;
        self.cursor += 1;
        Ok(value)
    }
    pub(super) fn peek_live_type(&self) -> Result<&'s Value> {
        self.ty(id(&self.peek()?["StorageLive"]).ok_or(FIXED)?)
    }
    pub(super) fn live(&mut self) -> Result<Id> {
        let row = self.next()?;
        let local = id(&row["StorageLive"]).ok_or(FIXED)?;
        require(
            *row == json!({"StorageLive":local})
                && self.allocated.insert(local)
                && self.live.insert(local)
                && self.scope.locals.contains_key(&local),
            FIXED,
        )?;
        Ok(local)
    }
    pub(super) fn dead(&mut self, locals: &[Id]) -> Result<()> {
        for &local in locals {
            require(
                *self.next()? == json!({"StorageDead":local}) && self.live.remove(&local),
                FIXED,
            )?;
        }
        Ok(())
    }
    pub(super) fn mention(&mut self, local: Id) -> Result<()> {
        require(
            *self.next()? == json!({"Borrowck":{"FakeRead":self.place(local)?}}),
            FIXED,
        )
    }
    pub(super) fn unit(&mut self, unit: &Value) -> Result<()> {
        let row = self.scope.statements.get(self.cursor).ok_or(FIXED)?;
        self.next()?;
        require(unit_return(&self.scope, row, unit)?, FIXED)
    }
    pub(super) fn position(&self) -> usize {
        self.cursor
    }
    pub(super) fn own(
        &mut self,
        source: &l::Source,
        records: &RecordContext<'_>,
        local: Id,
    ) -> Result<()> {
        let record = product(source, self.ty(local)?)?.0.def_id;
        self.place(local)?;
        require(self.owner.is_none(), CLEANUP)?;
        self.owner = Some(OwnedCleanup {
            local,
            releases: wire_drop::Releases::identify_records(
                source,
                records,
                &BTreeSet::from([record]),
            ),
            panic: records.vectors.panic_in_cleanup.ok_or(CLEANUP)?,
        });
        Ok(())
    }
    pub(super) fn release_moved(&mut self, local: Id) -> Result<()> {
        let owner = self.owner.take().ok_or(CLEANUP)?;
        require(owner.local == local, CLEANUP)?;
        let kind = self.next()?;
        owner.check(self, kind, false)
    }
    // Immediately after a Vec::new has moved into a freshly constructed
    // product there was no prior owned local to unwind. Keep this distinct
    // from the two-row cleanup required by the DOM constructor.
    pub(super) fn drop_initial_vector(
        &mut self,
        local: Id,
        records: &RecordContext<'_>,
    ) -> Result<()> {
        let kind = self.next()?;
        let place = self.place(local)?;
        let drop = &kind["Drop"];
        let pointer = &drop["fn_ptr"];
        let unwind = &drop["on_unwind"];
        require(
            self.owner.is_none()
                && *kind
                    == json!({"Drop":{"place":place,"kind":"Conditional","fn_ptr":pointer,"on_unwind":unwind}})
                && wire_views::body_region(
                    &pointer["generics"]["regions"][0],
                    self.scope.region_count,
                )
                && records.vectors.validate_drop_metadata(
                    &serde_json::from_value(place).map_err(|_| CLEANUP)?,
                    pointer,
                    &drop["kind"],
                )?
                && matches!(statements(unwind)?,[last] if last["kind"]=="UnwindResume"),
            CLEANUP,
        )
    }
    pub(super) fn drop_moved_vector(
        &mut self,
        local: Id,
        records: &RecordContext<'_>,
    ) -> Result<()> {
        let kind = self.next()?;
        let dropped = &kind["Drop"];
        let place = self.place(local)?;
        let pointer = &dropped["fn_ptr"];
        let unwind = &dropped["on_unwind"];
        let [cleanup, resume] = statements(unwind)? else {
            return Err(CLEANUP.into());
        };
        require(
            *kind
                == json!({"Drop":{"place":place, "kind":"Conditional", "fn_ptr":pointer, "on_unwind":unwind}})
                && wire_views::body_region(
                    &pointer["generics"]["regions"][0],
                    self.scope.region_count,
                )
                && records.vectors.validate_drop_metadata(
                    &serde_json::from_value(place).map_err(|_| CLEANUP)?,
                    pointer,
                    &dropped["kind"],
                )?
                && resume["kind"] == "UnwindResume",
            CLEANUP,
        )?;
        self.owner
            .as_ref()
            .ok_or(CLEANUP)?
            .check(self, &cleanup["kind"], true)
    }
    pub(super) fn finish(mut self) -> Result<()> {
        require(self.owner.is_none(), CLEANUP)?;
        require(
            *self.next()? == "Return"
                && self.cursor == self.scope.statements.len()
                && self.live == BTreeSet::from([0])
                && self.allocated.len() == self.scope.locals.len(),
            FIXED,
        )
    }
    pub(super) fn borrow(
        &mut self,
        dest: Id,
        place: Value,
        kind: &str,
        unit: &Value,
    ) -> Result<()> {
        let ty = self.ty(dest)?;
        let access = if kind == "Shared" { "Shared" } else { "Mut" };
        require(
            *ty == json!({"Untagged":{"Ref":[{"Body":self.scope.region(ty)?},place["ty"],access]}})
                && *self.next()? == borrow(self.place(dest)?, place, kind, unit),
            REGIONS,
        )
    }

    fn text_dest(&self, dest: Id, string: &Value) -> Result<()> {
        let ty = self.ty(dest)?;
        require(
            *ty == json!({"Untagged":{"Ref":[{"Body":self.scope.region(ty)?},string,"Shared"]}}),
            REGIONS,
        )
    }
    pub(super) fn text_copy(&mut self, dest: Id, local: Id) -> Result<()> {
        let place = self.deref(local)?;
        self.text_dest(dest, &place["ty"])?;
        let metadata = same_path(self.place(local)?, json!("PtrMetadata"), &unsigned("Usize"));
        require(
            *self.next()?
                == json!({"Assign":[self.place(dest)?,{"Ref":{
            "place":place,"kind":"Shared","ptr_metadata":{"Read":metadata}}}]}),
            REGIONS,
        )
    }
    pub(super) fn text(
        &mut self,
        records: &RecordContext<'_>,
        string: &Value,
    ) -> Result<(Id, Id, String)> {
        let dest = self.live()?;
        let local = self.live()?;
        self.text_dest(local, string)?;
        let kind = self.next()?;
        let raw = &kind["Assign"][1]["Ref"];
        let b: l::Borrow = serde_json::from_value(raw.clone()).map_err(|_| FIXED)?;
        let text = promoted_str::literal(&b, records)?;
        require(
            raw["place"]["ty"] == *string
                && *kind
                    == json!({"Assign":[self.place(local)?,{"Ref":{
            "place":raw["place"],"ptr_metadata":raw["ptr_metadata"],"kind":"Shared"}}]}),
            FIXED,
        )?;
        self.text_copy(dest, local)?;
        Ok((dest, local, text.to_owned()))
    }
    pub(super) fn read_word(
        &mut self,
        source: &l::Source,
        local: Id,
        copy: &Value,
    ) -> Result<(Id, usize)> {
        let dest = self.live()?;
        let base = self.deref(local)?;
        let (_, fields) = product(source, &base["ty"])?;
        let row = self.next()?;
        let field = id(&row["Assign"][1]["Use"][0]["Copy"][0]["kind"]["Projection"][1]["Field"][1])
            .ok_or(METHOD)?;
        let word = unsigned("U32");
        let place = same_path(base, json!({"Field":[null,field]}), &word);
        require(
            fields.get(field).is_some_and(|f| f["ty"] == word)
                && *self.ty(dest)? == word
                && *row
                    == json!({"Assign":[self.place(dest)?,{"Use":[{"Copy":[place,copy]},"Yes"]}]}),
            METHOD,
        )?;
        Ok((dest, field))
    }
    pub(super) fn call(
        &mut self,
        dest: Id,
        args: &[Value],
        count: usize,
        types: &[&Value],
        drop: Option<(Id, &RecordContext<'_>)>,
    ) -> Result<Id> {
        self.checked_call(dest, args, count, types, drop, None)
    }
    pub(super) fn push(
        &mut self,
        dest: Id,
        args: &[Value],
        types: &[&Value],
        records: &RecordContext<'_>,
    ) -> Result<()> {
        self.checked_call(dest, args, 1, types, None, Some(records))
            .map(|_| ())
    }
    fn checked_call(
        &mut self,
        dest: Id,
        args: &[Value],
        count: usize,
        types: &[&Value],
        drop: Option<(Id, &RecordContext<'_>)>,
        push: Option<&RecordContext<'_>>,
    ) -> Result<Id> {
        let kind = self.next()?;
        let call = &kind["Call"];
        let func = &call["call"]["func"]["Regular"];
        let target = id(&func["kind"]["Fun"]).ok_or(FIXED)?;
        let regions = func["generics"]["regions"].as_array().ok_or(REGIONS)?;
        require(
            regions.len() == count
                && regions.iter().all(|r| {
                    wire_views::body_region(r, self.scope.region_count)
                        && id(&r["Body"]).is_some_and(|i| self.regions.insert(i))
                }),
            REGIONS,
        )?;
        let traits = if let Some(records) = push {
            let typed: l::CallStatement =
                serde_json::from_value(call.clone()).map_err(|_| FIXED)?;
            require(records.vectors.validate_push_call(&typed)?, FIXED)?;
            func["generics"]["trait_refs"].clone()
        } else {
            json!([])
        };
        let expected = json!({"Regular":{"kind":{"Fun":target},"generics":{
            "regions":regions,"types":types,"const_generics":[],"trait_refs":traits}}});
        let unwind = &call["on_unwind"];
        require(
            *kind
                == json!({"Call":{"call":{"func":expected,"args":args,"safety":"Inherit"},
            "dest":self.place(dest)?,"on_unwind":unwind}}),
            FIXED,
        )?;
        let mut rows = statements(unwind)?;
        if let Some((result, records)) = drop {
            let (head, tail) = rows.split_first().ok_or(CLEANUP)?;
            let body: l::StructuredBody =
                serde_json::from_value(self.body.clone()).map_err(|_| CLEANUP)?;
            require(
                head["kind"]["Drop"]["place"] == self.place(result)?
                    && head["kind"]["Drop"]["kind"] == "Conditional"
                    && if self.owner.is_some() {
                        optional_drops::check_result_cleanup_slot(
                            &body,
                            records,
                            self.scope.region_count,
                            &head["kind"],
                        )?
                    } else {
                        optional_drops::check_result_only_unwind(
                            &body,
                            records,
                            self.scope.region_count,
                            unwind,
                        )?
                    },
                CLEANUP,
            )?;
            rows = tail;
        }
        if let Some(owner) = &self.owner {
            let (head, tail) = rows.split_first().ok_or(CLEANUP)?;
            owner.check(self, &head["kind"], true)?;
            rows = tail;
        }
        let (last, dead) = rows.split_last().ok_or(CLEANUP)?;
        require(
            last["kind"] == "UnwindResume"
                && dead.len() == self.args
                && dead
                    .iter()
                    .zip((1..=self.args).rev())
                    .all(|(row, i)| simple_lifetime(row, "StorageDead", i)),
            CLEANUP,
        )?;
        Ok(target)
    }
}

// A single owned product is active across straight-line calls. The caller
// proves its initialization and final move. Every intervening failure has
// the original allocation-only release followed by resume.
struct OwnedCleanup {
    local: Id,
    releases: wire_drop::Releases,
    panic: Id,
}
impl OwnedCleanup {
    fn check(&self, frame: &Frame<'_>, kind: &Value, unwinding: bool) -> Result<()> {
        let place = frame.place(self.local)?;
        let ty: l::Untagged<l::Type> =
            serde_json::from_value(place["ty"].clone()).map_err(|_| CLEANUP)?;
        let l::Type::Adt(adt) = ty.get() else {
            return Err(CLEANUP.into());
        };
        let drop = &kind["Drop"];
        let pointer = &drop["fn_ptr"];
        let unwind = &drop["on_unwind"];
        let [last] = statements(unwind)? else {
            return Err(CLEANUP.into());
        };
        let terminal = if unwinding {
            json!({"UnwindTerminate":["InCleanup",{"id":self.panic,"generics":empty()}]})
        } else {
            json!("UnwindResume")
        };
        require(
            *kind
                == json!({"Drop":{"place":place,"kind":"Conditional","fn_ptr":pointer,"on_unwind":unwind}})
                && last["kind"] == terminal
                && self
                    .releases
                    .accepts(adt, pointer, &drop["kind"], frame.scope.region_count)?,
            CLEANUP,
        )
    }
}
