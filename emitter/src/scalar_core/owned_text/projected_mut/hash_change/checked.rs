//! One checked text producer, two short-circuit comparisons, and a single
//! fieldless-enum store. The error arm has its own source-derived tag.
use super::*;
use crate::scalar_core::optional_drops;

const INVALID: &str = "expected a checked text selection before the enum update";

pub(crate) struct Update {
    pub(crate) route: Route,
    pub(crate) error: u32,
}

impl Update {
    pub(crate) fn hosts(&self) -> [l::Id; 3] {
        let [first, second] = self.route.comparison_hosts;
        [self.route.producer_host, first, second]
    }
}

// Each temporary has exactly one role. Its type, construction and retirement
// are checked on every path, including both edges of a comparison.
struct Frame<'a, 's> {
    scope: Scope<'a>,
    records: &'a RecordContext<'s>,
    source: &'s l::Source,
    roles: BTreeSet<l::Id>,
}

impl Frame<'_, '_> {
    fn temp(&mut self, place: &Value, live: &Value, dead: &Value) -> Result<()> {
        let local = self.scope.local(place)?;
        if local <= 1 || !self.roles.insert(local) {
            return Err(INVALID.into());
        }
        check_lifetimes([(live, dead, local)])
    }

    fn text_loan<'a>(&self, row: &'a Value, base: &Value, string: &Value) -> Result<&'a Value> {
        let (place, from, meta) = borrow(row, "Shared")?;
        let l::StatementKind::Assign(_, l::Rvalue::Ref(b)) = typed_statement(row)?.kind else {
            return Err(INVALID.into());
        };
        promoted_str::reborrow(&b)?;
        if reference(&place["ty"], "Shared", self.scope.bound)? != string
            || *from != dereference(self.scope.local(base)?, &base["ty"], string)
            || meta["Read"]["kind"]["Projection"][0] != *base
        {
            return Err(INVALID.into());
        }
        Ok(place)
    }

    fn compare<'a>(&mut self, steps: &'a [Value], view: &Value) -> Result<Comparison<'a>> {
        let [
            live_test,
            live_lhs,
            left,
            live_rhs,
            live_text,
            literal,
            right,
            invoke,
            switch,
            dead_test,
        ] = steps
        else {
            return Err(INVALID.into());
        };
        let string = reference(&view["ty"], "Shared", self.scope.bound)?;
        let lhs = self.text_loan(left, view, string)?;
        let (label, global, _) = borrow(literal, "Shared")?;
        let text = literal_value(literal, self.records)?.to_owned();
        if reference(&label["ty"], "Shared", self.scope.bound)? != string || global["ty"] != *string
        {
            return Err(INVALID.into());
        }
        let rhs = self.text_loan(right, label, string)?;
        let call = typed_call(invoke)?;
        let raw = &invoke["kind"]["Call"];
        let inputs = &raw["call"]["func"]["Regular"]["generics"]["regions"];
        if !host_window::call_arguments(&call, 2, self.scope.bound)
            || inputs[0] == inputs[1]
            || raw["call"]["args"] != json!([moved(lhs), moved(rhs)])
        {
            return Err(INVALID.into());
        }
        let host =
            host_window::checked_comparison(self.source, self.records, host_window::target(&call))?;
        let (yes, no) = boolean_arms(switch, &raw["dest"])?;
        let [dead_label, dead_rhs, dead_lhs, hit] = rows(yes)? else {
            return Err(INVALID.into());
        };
        let [a, b, c, miss @ ..] = rows(no)? else {
            return Err(INVALID.into());
        };
        for (x, y) in [(a, dead_label), (b, dead_rhs), (c, dead_lhs)] {
            if x["kind"] != y["kind"] {
                return Err(INVALID.into());
            }
        }
        self.temp(&raw["dest"], live_test, dead_test)?;
        self.temp(label, live_text, dead_label)?;
        self.temp(lhs, live_lhs, dead_lhs)?;
        self.temp(rhs, live_rhs, dead_rhs)?;
        Ok(Comparison {
            host,
            text,
            invoke,
            hit,
            miss,
        })
    }
}

struct Comparison<'a> {
    host: l::Id,
    text: String,
    invoke: &'a Value,
    hit: &'a Value,
    miss: &'a [Value],
}

fn result_arms<'a>(switch: &'a Value, slot: &Value) -> Result<(&'a [Value], &'a Value)> {
    let choice = &switch["kind"]["Switch"];
    let adt = &slot["ty"]["Untagged"]["Adt"];
    let variant = |i| {
        tag(json!({"kind":{"Discriminant":[adt,i]},
        "ty":tag(json!({"Scalar":{"Integer":{"Signed":"Isize"}}}))}))
    };
    let Some([yes, no]) = choice["branches"].as_array().map(Vec::as_slice) else {
        return Err(INVALID.into());
    };
    let [err] = rows(no)? else {
        return Err(INVALID.into());
    };
    if choice["data"]
        != json!({"scrutinee":{"Discriminant":slot},
        "branches":[[variant(0),0],[variant(1),1]],"fallback":null})
    {
        return Err(INVALID.into());
    }
    Ok((rows(yes)?, err))
}

pub(crate) fn check(
    source: &l::Source,
    id: l::Id,
    model: &Value,
    records: &RecordContext<'_>,
) -> Result<Update> {
    let decl = declared(source, id)?;
    let raw = &decl.body["Structured"];
    let scope = Scope::new(raw)?;
    let unit = scope.unit()?;
    let model_ref = local_type(scope.slots, 1)?;
    callable(source, id, model, "Mut", &[], unit)?;
    if raw["locals"]["arg_count"] != 1 || reference(model_ref, "Mut", scope.bound)? != model {
        return Err(INVALID.into());
    }
    let mut f = Frame {
        source,
        scope,
        records,
        roles: BTreeSet::new(),
    };
    let [
        live_ret,
        live_selection,
        live_result,
        produce,
        choice,
        read_selection,
        release,
        dead_result,
        live_call,
        live_arg,
        reserve,
        live_copy,
        copy,
        store,
        dead_copy,
        dead_arg,
        dead_call,
        ret,
        dead_selection,
        dead_input,
        end,
    ] = rows(&raw["body"])?
    else {
        return Err(INVALID.into());
    };
    let producer = typed_call(produce)?;
    let slot = &produce["kind"]["Call"]["dest"];
    f.temp(slot, live_result, dead_result)?;
    let parsed = parse_type(&slot["ty"])?;
    let l::Type::Adt(result) = parsed.get() else {
        return Err(INVALID.into());
    };
    let producer_host =
        host_window::checked_text(source, records, host_window::target(&producer), result)?;
    if !host_window::call_arguments(&producer, 0, f.scope.bound) || !producer.call.args.is_empty() {
        return Err(INVALID.into());
    }
    ends(&produce["kind"]["Call"]["on_unwind"], &[1], "UnwindResume")?;
    let (ok, err) = result_arms(choice, slot)?;
    let [
        live_owner,
        take,
        live_view,
        live_loan,
        borrow_owner,
        as_str,
        dead_loan,
        read_view,
        comparisons @ ..,
        dead_view,
        drop_owner,
        dead_owner,
    ] = ok
    else {
        return Err(INVALID.into());
    };
    let owner = &take["kind"]["Assign"][0];
    f.temp(owner, live_owner, dead_owner)?;
    let string = &slot["ty"]["Untagged"]["Adt"]["generics"]["types"][0];
    let projection = json!({"kind":{"Projection":[slot,{"Field":[0,0]}]},"ty":string});
    if owner["ty"] != *string || take["kind"] != assign(owner, &use_operand(moved(&projection))) {
        return Err(INVALID.into());
    }
    let loan = f
        .scope
        .reborrow(borrow_owner, "Shared", "Shared", owner, string)?;
    f.temp(loan, live_loan, dead_loan)?;
    let view = &as_str["kind"]["Call"]["dest"];
    f.temp(view, live_view, dead_view)?;
    let view_call = typed_call(as_str)?;
    declared(source, host_window::target(&view_call))?;
    if !records.owned_text.validate_as_str_call(&view_call, true)?
        || !host_window::call_arguments(&view_call, 1, f.scope.bound)
        || as_str["kind"]["Call"]["call"]["args"] != json!([moved(loan)])
        || read_view["kind"] != json!({"Borrowck":{"FakeRead":view}})
    {
        return Err(INVALID.into());
    }
    let first = f.compare(comparisons, view)?;
    let second = f.compare(first.miss, view)?;
    let [miss] = second.miss else {
        return Err(INVALID.into());
    };
    let selected = &copy["kind"]["Assign"][1]["Use"][0]["Copy"][0];
    let storage = &copy["kind"]["Assign"][0];
    f.temp(selected, live_selection, dead_selection)?;
    f.temp(storage, live_copy, dead_copy)?;
    check_enum_copy(copy, storage, selected, &records.enums)?;
    let ty = &selected["ty"];
    let parsed = parse_type(ty)?;
    let l::Type::Adt(adt) = parsed.get() else {
        return Err(INVALID.into());
    };
    let value = |row: &Value| {
        let variant = id_value(&row["kind"]["Assign"][1]["Aggregate"][0]["Adt"][1])?;
        if row["kind"] != assign(selected, &aggregate(ty, Some(variant))) {
            return Err(INVALID.into());
        }
        records.enums.constructor_tag(adt, variant)
    };
    let values = [value(first.hit)?, value(second.hit)?, value(miss)?];
    let error = value(err)?;
    let arg = f.scope.reborrow(
        reserve,
        "TwoPhaseMut",
        "Mut",
        &dereference(1, model_ref, model),
        model,
    )?;
    f.temp(arg, live_arg, dead_arg)?;
    let setter = host_window::target(&typed_call(store)?);
    f.scope.call(store, setter, &[moved(arg), moved(storage)])?;
    f.temp(&store["kind"]["Call"]["dest"], live_call, dead_call)?;
    ends(&store["kind"]["Call"]["on_unwind"], &[1], "UnwindResume")?;
    let setter = callable(source, setter, model, "Mut", &[ty], unit)?;
    let (filter, write) = check_setter(source, setter, ty, &records.enums)?;
    if read_selection["kind"] != json!({"Borrowck":{"FakeRead":selected}})
        || live_ret["kind"] != json!({"StorageLive":0})
        || ret["kind"] != assign(&local_place(0, unit), &aggregate(unit, None))
        || dead_input["kind"] != json!({"StorageDead":1})
        || end["kind"] != "Return"
        || f.roles.len() + 2 != f.scope.slots.len()
    {
        return Err(INVALID.into());
    }
    let l::Body::Structured(body) =
        serde_json::from_value(decl.body.clone()).map_err(|_| INVALID)?
    else {
        return Err(INVALID.into());
    };
    f.cleanup(
        &body,
        [owner, slot],
        [drop_owner, release],
        [as_str, first.invoke, second.invoke],
    )?;
    Ok(Update {
        route: Route {
            enum_type: adt.id,
            producer_host,
            comparison_hosts: [first.host, second.host],
            filter,
            write,
            labels: [first.text, second.text],
            values,
            comparisons: [super::id(first.invoke)?, super::id(second.invoke)?],
        },
        error,
    })
}

impl Frame<'_, '_> {
    fn cleanup(
        &self,
        body: &l::StructuredBody,
        [owner, slot]: [&Value; 2],
        [release_string, release_result]: [&Value; 2],
        uses: [&Value; 3],
    ) -> Result<()> {
        let panic = l::generated_destruct::panic_in_cleanup(self.source)?.ok_or(INVALID)?;
        let terminal = json!({"UnwindTerminate":["InCleanup",{"id":panic,"generics":arguments(json!([]),json!([]))}]});
        let glue = self.records.owned_text.standard_destructor(self.source)?;
        let string_drop = |row: &Value| {
            let drop = &row["kind"]["Drop"];
            if drop["place"] != *owner {
                return Err(INVALID.to_owned());
            }
            wire_drop::check_pointer(
                &drop["fn_ptr"],
                &drop["kind"],
                "Conditional",
                glue,
                json!([]),
                self.scope.bound,
            )
        };
        let result_cleanup = |steps: &[Value]| {
            let [drop, dead, exit] = steps else {
                return Err(INVALID.to_owned());
            };
            if drop["kind"]["Drop"]["place"] != *slot
                || !optional_drops::check_result_cleanup_slot(
                    body,
                    self.records,
                    self.scope.bound,
                    &drop["kind"],
                )?
                || dead["kind"] != json!({"StorageDead":1})
                || exit["kind"] != "UnwindResume"
            {
                return Err(INVALID.to_owned());
            }
            ends(&drop["kind"]["Drop"]["on_unwind"], &[1], terminal.clone())
        };
        for row in uses {
            let [string, rest @ ..] = rows(&row["kind"]["Call"]["on_unwind"])? else {
                return Err(INVALID.into());
            };
            string_drop(string)?;
            ends(&string["kind"]["Drop"]["on_unwind"], &[1], terminal.clone())?;
            result_cleanup(rest)?;
        }
        string_drop(release_string)?;
        result_cleanup(rows(&release_string["kind"]["Drop"]["on_unwind"])?)?;
        if release_result["kind"]["Drop"]["place"] != *slot {
            return Err(INVALID.into());
        }
        optional_drops::check_result_release(
            body,
            self.records,
            self.scope.bound,
            &release_result["kind"],
        )?;
        ends(
            &release_result["kind"]["Drop"]["on_unwind"],
            &[1],
            "UnwindResume",
        )
    }
}
