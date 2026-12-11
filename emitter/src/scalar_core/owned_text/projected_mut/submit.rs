//! Compose the original private submit schedule without granting external
//! capture, public ABI access or authorization to lower either local callee.
use super::*;
use crate::scalar_core::{
    RecordContext,
    readonly_host_leaf::{self, Input, Output},
};
use std::{collections::BTreeMap, ptr};

const SOURCE: &str = "submit requires its original closed call and branch schedule";
const LITERAL: &str = "submit promoted text does not match the authorized content";
const EDGE: &str = "submit requires its exact original cleanup";

/// The caller supplies its checked dispatch target, live nominal capabilities,
/// and the definitions of the independently checked local dependencies.
pub(crate) struct Authority<'source> {
    pub(crate) callee: &'source l::Declaration,
    pub(crate) app: l::Id,
    pub(crate) event: l::Id,
    pub(crate) model_field: usize,
    pub(crate) prevent: &'source l::Declaration,
    pub(crate) required: &'source l::Declaration,
    pub(crate) read_value: &'source l::Declaration,
    pub(crate) model_update: &'source l::Declaration,
    pub(crate) clear: &'source l::Declaration,
    pub(crate) apply: &'source l::Declaration,
    pub(crate) selector: &'source str,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Statement {
    pub(crate) position: usize,
    pub(crate) id: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Call {
    pub(crate) statement: Statement,
    pub(crate) function: l::Id,
    pub(crate) host: Option<l::Id>,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Witness {
    pub(crate) declaration: l::Id,
    pub(crate) prevent: Call,
    pub(crate) required: Call,
    pub(crate) value: Call,
    pub(crate) reservation: Sites,
    pub(crate) append_callee: l::Id,
    pub(crate) append: schedule::Schedule,
    pub(crate) changed: Statement,
    /// Positions in the checked true arm.
    pub(crate) clear: Call,
    pub(crate) apply: Call,
    pub(crate) release: Statement,
}

struct Body<'source> {
    source: &'source l::Source,
    rows: &'source [Value],
    slots: &'source [Value],
    unit: &'source Value,
    bound: u64,
    ids: BTreeMap<u64, usize>,
}

struct Prelude<'source> {
    prevent: Call,
    required: Call,
    value: Call,
    element: &'source Value,
    text: &'source Value,
    title: &'source Value,
}

pub(crate) fn check(
    source: &l::Source,
    records: &RecordContext<'_>,
    authority: Authority<'_>,
) -> Result<Witness> {
    for declaration in [
        authority.callee,
        authority.prevent,
        authority.required,
        authority.read_value,
        authority.model_update,
        authority.clear,
        authority.apply,
    ] {
        if !ptr::eq(declaration, declared(source, declaration.def_id)?) {
            return Err(SOURCE.into());
        }
    }
    if !matches!(
        serde_json::from_value::<l::Body>(authority.callee.body.clone()),
        Ok(l::Body::Structured(_))
    ) {
        return Err(SOURCE.into());
    }
    let raw = &authority.callee.body["Structured"];
    let rows = array(&raw["body"]["statements"])?;
    let slots = array(&raw["locals"]["locals"])?;
    let unit = local_type(slots, 0)?;
    let bound = raw["bound_body_regions"].as_u64().ok_or(SOURCE)?;
    let mut ids = BTreeMap::new();
    schedule::count_statement_ids(&raw["body"], &mut ids);
    let body = Body {
        source,
        rows,
        slots,
        unit,
        bound,
        ids,
    };

    // The existing binder owns the reservation, as_str, activation, and
    // retirement. Its separate mutation witness checks the target's append.
    let mut projected = rows.iter().enumerate().filter(|(_, row)| {
        let reference = &row["kind"]["Assign"][1]["Ref"];
        reference["kind"] == "Mut"
            && reference["place"]["kind"]["Projection"][1]
                .get("Field")
                .is_some()
    });
    let (capture, _) = projected.next().ok_or(SOURCE)?;
    if projected.next().is_some() {
        return Err(SOURCE.into());
    }
    let activation = rows
        .get(capture.checked_add(9).ok_or(SOURCE)?)
        .ok_or(SOURCE)?;
    let append_callee = host_window::target(&typed_call(activation)?);
    if append_callee != authority.model_update.def_id {
        return Err(SOURCE.into());
    }
    let reservation = super::check(source, authority.callee.def_id, capture, append_callee)?;
    if reservation.field != authority.model_field || reservation.parent != 1 {
        return Err(SOURCE.into());
    }
    let append = schedule::check_body(source, append_callee)?;
    let app_ref = local_type(slots, reservation.parent)?;
    let app = reference(app_ref, "Mut", bound)?;
    if record(source, app)?.def_id != authority.app {
        return Err(SOURCE.into());
    }

    let prelude = body.prelude(records, &authority, capture)?;
    let title_local = check_local(slots, prelude.title)?;
    if rows[reservation.string_view - 1]["kind"]["Assign"][1]["Ref"]["place"] != *prelude.title {
        return Err(SOURCE.into());
    }
    let bool_ty = tag(json!({"Scalar":"Bool"}));
    let changed = &activation["kind"]["Call"]["dest"];
    let changed_local = check_local(slots, changed)?;
    let [
        condition_live,
        guard_copy,
        dispatch,
        condition_dead,
        changed_dead,
        release,
        title_dead,
        element_dead,
        event_dead,
        app_dead,
        returns,
    ] = &rows[reservation.end..]
    else {
        return Err(SOURCE.into());
    };
    let (condition, value) = assign(guard_copy)?;
    let condition_local = check_local(slots, condition)?;
    let bool_copy = readonly_host_leaf::copy_bool(source)?;
    if condition["ty"] != bool_ty
        || *value != json!({"Use":[{"Copy":[changed,bool_copy]},"Yes"]})
        || dispatch["kind"]["Switch"]["data"]
            != json!({
                "scrutinee":{"Value":moved(condition)},
                "branches":[[tag(json!({"kind":{"Bool":false},"ty":bool_ty})),1]],
                "fallback":0
            })
    {
        return Err(SOURCE.into());
    }
    let [changed_arm, unchanged_arm] = array(&dispatch["kind"]["Switch"]["branches"])? else {
        return Err(SOURCE.into());
    };
    let [no_effect] = array(&unchanged_arm["statements"])? else {
        return Err(SOURCE.into());
    };
    body.unit_result(no_effect)?;
    let (clear, apply) =
        body.changed_arm(records, &authority, changed_arm, &prelude, app_ref, app)?;
    let (glue, panic) = body.cleanup_glue(records)?;
    let region = check_cleanup(activation, prelude.title, &[2, 1], bound, glue, panic)?;
    let arms = array(&changed_arm["statements"])?;
    for call in [&clear, &apply] {
        let found = check_cleanup(
            &arms[call.statement.position],
            prelude.title,
            &[2, 1],
            bound,
            glue,
            panic,
        )
        .map_err(|_| EDGE)?;
        if found != region {
            return Err(EDGE.into());
        }
    }

    let release_drop = &release["kind"]["Drop"];
    if release_drop["place"] != *prelude.title
        || release_drop["fn_ptr"]["generics"]["regions"][0] == region
        || returns["kind"] != "Return"
    {
        return Err(EDGE.into());
    }
    wire_drop::check_pointer(
        &release_drop["fn_ptr"],
        &release_drop["kind"],
        "Conditional",
        glue,
        json!([]),
        bound,
    )
    .map_err(|_| EDGE)?;
    body.cleanup_free(&release_drop["on_unwind"])?;
    for (row, operation, local) in [
        (condition_live, "StorageLive", condition_local),
        (condition_dead, "StorageDead", condition_local),
        (changed_dead, "StorageDead", changed_local),
        (title_dead, "StorageDead", title_local),
        (
            element_dead,
            "StorageDead",
            check_local(slots, prelude.element)?,
        ),
        (event_dead, "StorageDead", 2),
        (app_dead, "StorageDead", 1),
    ] {
        marker(row, operation, local)?;
    }
    if condition_local <= 2
        || [
            changed_local,
            title_local,
            check_local(slots, prelude.element)?,
        ]
        .contains(&condition_local)
        || rows[..reservation.end]
            .iter()
            .any(|row| mentions(row, condition_local))
        || body.ids.values().any(|count| *count != 1)
    {
        return Err(SOURCE.into());
    }

    Ok(Witness {
        declaration: authority.callee.def_id,
        prevent: prelude.prevent,
        required: prelude.required,
        value: prelude.value,
        reservation,
        append_callee,
        append,
        changed: body.site(rows, dispatch)?,
        clear,
        apply,
        release: body.site(rows, release)?,
    })
}

impl<'source> Body<'source> {
    fn prelude(
        &self,
        records: &RecordContext<'_>,
        authority: &Authority<'_>,
        capture: usize,
    ) -> Result<Prelude<'source>> {
        let [
            live_return,
            live_prevent,
            live_event_loan,
            prepare_event,
            prevent,
            dead_event_loan,
            dead_prevent,
            live_element,
            live_selector,
            live_literal,
            selector,
            selector_loan,
            required,
            dead_selector,
            read_element,
            dead_literal,
            live_title,
            live_element_loan,
            prepare_element,
            value,
            dead_element_loan,
            read_title,
        ] = self
            .rows
            .get(..capture.checked_sub(3).ok_or(SOURCE)?)
            .ok_or(SOURCE)?
        else {
            return Err(SOURCE.into());
        };

        let event_ref = local_type(self.slots, 2)?;
        let event = reference(event_ref, "Shared", self.bound)?;
        if record(self.source, event)?.def_id != authority.event {
            return Err(SOURCE.into());
        }
        let event_loan = self.shared(prepare_event, &dereference(2, event_ref, event), event)?;
        let prevent = self.checked_leaf(
            records,
            self.rows,
            prevent,
            json!([moved(event_loan)]),
            Leaf {
                declaration: authority.prevent,
                receiver: authority.event,
                args: &[Input::ReceiverField(0)],
                result: Output::Unit,
                output: self.unit,
            },
        )?;
        let prevent_result = &self.rows[prevent.statement.position]["kind"]["Call"]["dest"];
        let (promoted, forwarded, text) =
            self.promoted(records, selector, selector_loan, authority.selector)?;
        let required = self.call(self.rows, required, 1, json!([moved(forwarded)]))?;
        if required.function != authority.required.def_id {
            return Err(SOURCE.into());
        }
        let element = &self.rows[required.statement.position]["kind"]["Call"]["dest"];
        let element_ty = &element["ty"];
        let element_nominal = record(self.source, element_ty)?.def_id;
        closed(authority.required, &[formal(text)], element_ty)?;
        let element_loan = self.shared(prepare_element, element, element_ty)?;
        let title = &value["kind"]["Call"]["dest"];
        if !records
            .owned_text
            .is_string(parse_type(&title["ty"])?.get())
        {
            return Err(SOURCE.into());
        }
        let value = self.checked_leaf(
            records,
            self.rows,
            value,
            json!([moved(element_loan)]),
            Leaf {
                declaration: authority.read_value,
                receiver: element_nominal,
                args: &[Input::ReceiverField(0)],
                result: Output::OwnedString,
                output: &title["ty"],
            },
        )?;
        for site in [&prevent, &required, &value] {
            self.cleanup_free(&self.rows[site.statement.position]["kind"]["Call"]["on_unwind"])?;
        }
        for (row, operation, place) in [
            (live_prevent, "StorageLive", prevent_result),
            (live_event_loan, "StorageLive", event_loan),
            (dead_event_loan, "StorageDead", event_loan),
            (dead_prevent, "StorageDead", prevent_result),
            (live_element, "StorageLive", element),
            (live_selector, "StorageLive", forwarded),
            (live_literal, "StorageLive", promoted),
            (dead_selector, "StorageDead", forwarded),
            (dead_literal, "StorageDead", promoted),
            (live_title, "StorageLive", title),
            (live_element_loan, "StorageLive", element_loan),
            (dead_element_loan, "StorageDead", element_loan),
        ] {
            marker(row, operation, check_local(self.slots, place)?)?;
        }
        distinct(
            self.slots,
            &[
                prevent_result,
                event_loan,
                element,
                promoted,
                forwarded,
                title,
                element_loan,
            ],
        )?;
        marker(live_return, "StorageLive", 0)?;
        if read_element["kind"] != json!({"Borrowck":{"FakeRead":element}})
            || read_title["kind"] != json!({"Borrowck":{"FakeRead":title}})
        {
            return Err(SOURCE.into());
        }
        Ok(Prelude {
            prevent,
            required,
            value,
            element,
            text,
            title,
        })
    }

    fn changed_arm(
        &self,
        records: &RecordContext<'_>,
        authority: &Authority<'_>,
        arm: &Value,
        prelude: &Prelude<'_>,
        app_ref: &Value,
        app: &Value,
    ) -> Result<(Call, Call)> {
        let rows = array(&arm["statements"])?;
        let [
            live_clear,
            live_element_loan,
            prepare_clear,
            live_text,
            live_literal,
            literal,
            text_loan,
            clear,
            dead_text,
            dead_element_loan,
            dead_literal,
            dead_clear,
            live_apply,
            live_app_loan,
            prepare_apply,
            apply,
            dead_app_loan,
            dead_apply,
            ret,
        ] = rows
        else {
            return Err(SOURCE.into());
        };
        let element = prelude.element;
        let receiver = self.shared(prepare_clear, element, &element["ty"])?;
        let (literal, text, type_) = self.promoted(records, literal, text_loan, "")?;
        if type_ != prelude.text {
            return Err(SOURCE.into());
        }
        let clear_site = self.checked_leaf(
            records,
            rows,
            clear,
            json!([moved(receiver), moved(text)]),
            Leaf {
                declaration: authority.clear,
                receiver: record(self.source, &element["ty"])?.def_id,
                args: &[Input::ReceiverField(0), Input::Argument(1)],
                result: Output::Unit,
                output: self.unit,
            },
        )?;
        let app_loan = self.shared(prepare_apply, &dereference(1, app_ref, app), app)?;
        let bool_ty = tag(json!({"Scalar":"Bool"}));
        let apply_site = self.call(
            rows,
            apply,
            1,
            json!([
                moved(app_loan),{"Const":tag(json!({"kind":{"Bool":true},"ty":bool_ty}))}
            ]),
        )?;
        let applied = &apply["kind"]["Call"]["dest"];
        if apply_site.function != authority.apply.def_id || applied["ty"] != *self.unit {
            return Err(SOURCE.into());
        }
        closed(authority.apply, &[formal(app), bool_ty], self.unit)?;
        let cleared = &clear["kind"]["Call"]["dest"];
        for (row, operation, place) in [
            (live_clear, "StorageLive", cleared),
            (live_element_loan, "StorageLive", receiver),
            (live_text, "StorageLive", text),
            (live_literal, "StorageLive", literal),
            (dead_text, "StorageDead", text),
            (dead_element_loan, "StorageDead", receiver),
            (dead_literal, "StorageDead", literal),
            (dead_clear, "StorageDead", cleared),
            (live_apply, "StorageLive", applied),
            (live_app_loan, "StorageLive", app_loan),
            (dead_app_loan, "StorageDead", app_loan),
            (dead_apply, "StorageDead", applied),
        ] {
            marker(row, operation, check_local(self.slots, place)?)?;
        }
        let temporaries = [cleared, receiver, text, literal, applied, app_loan];
        distinct(
            self.slots,
            &[
                cleared,
                receiver,
                text,
                literal,
                applied,
                app_loan,
                prelude.element,
                prelude.title,
            ],
        )?;
        for local in temporaries {
            let local = check_local(self.slots, local)?;
            if self
                .rows
                .iter()
                .filter(|row| row["kind"].get("Switch").is_none())
                .any(|row| mentions(row, local))
            {
                return Err(SOURCE.into());
            }
        }
        self.unit_result(ret)?;
        Ok((clear_site, apply_site))
    }
}

struct Leaf<'a> {
    declaration: &'a l::Declaration,
    receiver: l::Id,
    args: &'a [Input],
    result: Output,
    output: &'a Value,
}

impl Body<'_> {
    fn site(&self, rows: &[Value], row: &Value) -> Result<Statement> {
        let position = rows
            .iter()
            .position(|candidate| ptr::eq(candidate, row))
            .ok_or(SOURCE)?;
        let id = row["id"]
            .as_u64()
            .filter(|id| self.ids.get(id) == Some(&1))
            .ok_or(SOURCE)?;
        Ok(Statement { position, id })
    }

    fn call(&self, rows: &[Value], row: &Value, regions: usize, arguments: Value) -> Result<Call> {
        let call = typed_call(row)?;
        let raw = &row["kind"]["Call"];
        let reference_regions = array(&raw["call"]["func"]["Regular"]["generics"]["regions"])?;
        if !host_window::call_arguments(&call, regions, self.bound)
            || reference_regions
                .iter()
                .filter_map(|region| region["Body"].as_u64())
                .collect::<BTreeSet<_>>()
                .len()
                != regions
            || raw["call"]["args"] != arguments
        {
            return Err(SOURCE.into());
        }
        check_local(self.slots, &raw["dest"])?;
        Ok(Call {
            statement: self.site(rows, row)?,
            function: host_window::target(&call),
            host: None,
        })
    }

    fn checked_leaf(
        &self,
        records: &RecordContext<'_>,
        rows: &[Value],
        row: &Value,
        arguments: Value,
        expected: Leaf<'_>,
    ) -> Result<Call> {
        let mut call = self.call(rows, row, expected.args.len(), arguments)?;
        if call.function != expected.declaration.def_id {
            return Err(SOURCE.into());
        }
        let leaf = readonly_host_leaf::check(self.source, expected.declaration, records)?;
        if leaf.receiver != expected.receiver
            || leaf.arguments != expected.args
            || leaf.result != expected.result
            || leaf.static_text_argument.is_some()
            || row["kind"]["Call"]["dest"]["ty"] != *expected.output
        {
            return Err(SOURCE.into());
        }
        call.host = Some(leaf.host);
        Ok(call)
    }

    fn shared<'a>(&self, row: &'a Value, source: &Value, ty: &Value) -> Result<&'a Value> {
        let (destination, borrowed, metadata) = borrow(row, "Shared")?;
        check_local(self.slots, destination)?;
        if borrowed != source
            || reference(&destination["ty"], "Shared", self.bound)? != ty
            || *metadata != thin(self.unit)
        {
            return Err(SOURCE.into());
        }
        Ok(destination)
    }

    fn promoted<'a>(
        &self,
        records: &RecordContext<'_>,
        original: &'a Value,
        reborrow: &'a Value,
        expect: &str,
    ) -> Result<(&'a Value, &'a Value, &'a Value)> {
        let (promoted, place, _) = borrow(original, "Shared")?;
        let (forwarded, projected, metadata) = borrow(reborrow, "Shared")?;
        let local = check_local(self.slots, promoted)?;
        check_local(self.slots, forwarded)?;
        let ty = reference(&promoted["ty"], "Shared", self.bound)?;
        let l::StatementKind::Assign(_, l::Rvalue::Ref(origin)) = typed_statement(original)?.kind
        else {
            return Err(SOURCE.into());
        };
        let l::StatementKind::Assign(_, l::Rvalue::Ref(copy)) = typed_statement(reborrow)?.kind
        else {
            return Err(SOURCE.into());
        };
        let width = tag(json!({"Scalar":{"Integer":{"Unsigned":"Usize"}}}));
        if !records.owned_text.canonical_str(parse_type(ty)?.get())
            || &place["ty"] != ty
            || reference(&forwarded["ty"], "Shared", self.bound)? != ty
            || *projected != dereference(local, &promoted["ty"], ty)
            || *metadata
                != json!({"Read":{"kind":{"Projection":[promoted,"PtrMetadata"]},"ty":width}})
            || !matches!(promoted_str::reborrow(&copy)?.kind, l::PlaceKind::Local(id) if id == local)
        {
            return Err(SOURCE.into());
        }
        if promoted_str::literal(&origin, records)? != expect {
            return Err(LITERAL.into());
        }
        Ok((promoted, forwarded, ty))
    }

    fn cleanup_free(&self, block: &Value) -> Result<()> {
        let rows = array(&block["statements"])?;
        if !matches!(rows, [event, app, resume] if event["kind"] == json!({"StorageDead":2})
            && app["kind"] == json!({"StorageDead":1}) && resume["kind"] == "UnwindResume")
        {
            return Err(EDGE.into());
        }
        Ok(())
    }

    fn cleanup_glue(&self, records: &RecordContext<'_>) -> Result<(l::Id, l::Id)> {
        let glue = records.owned_text.standard_destructor(self.source)?;
        let panic = l::generated_destruct::panic_in_cleanup(self.source)?.ok_or(EDGE)?;
        Ok((glue, panic))
    }

    fn unit_result(&self, row: &Value) -> Result<()> {
        if row["kind"]
            != json!({"Assign":[local_place(0,self.unit),{
                "Aggregate":[{"Adt":[self.unit["Untagged"]["Adt"],null,null]},[]]
            }]})
        {
            return Err(SOURCE.into());
        }
        Ok(())
    }
}

fn array(value: &Value) -> Result<&[Value]> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| SOURCE.into())
}

fn moved(place: &Value) -> Value {
    json!({"Move":place})
}

fn assign(row: &Value) -> Result<(&Value, &Value)> {
    let [place, value] = array(&row["kind"]["Assign"])? else {
        return Err(SOURCE.into());
    };
    Ok((place, value))
}

fn marker(row: &Value, operation: &str, local: l::Id) -> Result<()> {
    (row["kind"] == json!({ operation:local }))
        .then_some(())
        .ok_or_else(|| SOURCE.into())
}

fn distinct(slots: &[Value], places: &[&Value]) -> Result<()> {
    let mut seen = BTreeSet::new();
    for place in places {
        let local = check_local(slots, place)?;
        if local <= 2 || !seen.insert(local) {
            return Err(SOURCE.into());
        }
    }
    Ok(())
}

fn formal(referent: &Value) -> Value {
    tag(json!({"Ref":[{"Var":{"Free":0}},referent,"Shared"]}))
}

fn closed(declaration: &l::Declaration, inputs: &[Value], output: &Value) -> Result<()> {
    let binder = parameters(json!([{"index":0,"name":null,"variance":"Covariant",
        "mutability":"Unknown","late_bound":true}]));
    if !declaration.item_meta.is_local
        || declaration.item_meta.is_extern
        || declaration.item_meta.opacity != "Transparent"
        || declaration.src != "Normal"
        || declaration.body.get("Structured").is_none()
        || serde_json::to_value(&declaration.generics).ok() != Some(binder)
        || declaration.signature
            != json!({"abi":"Rust","is_unsafe":false,"is_variadic":false,
            "inputs":inputs,"output":output})
    {
        return Err(SOURCE.into());
    }
    Ok(())
}

#[cfg(test)]
mod tests;
