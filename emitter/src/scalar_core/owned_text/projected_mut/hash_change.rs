//! A dispatch arm that clears an optional field, calls a route with a
//! projected mutable loan, then calls the readonly consumer with the parent.
use super::*;
use crate::scalar_core::{RecordContext, dispatch_prefix, fieldless_enums, vectors};

pub(crate) mod apply;
pub(crate) mod checked;

const SHAPE: &str =
    "route dispatch requires a distinct option write, mutable capture and readonly parent call";

pub(crate) struct Targets {
    pub(crate) route: l::Id,
    pub(crate) render: l::Id,
    pub(crate) setter: l::Id,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Sites {
    pub(crate) arm: usize,
    pub(crate) clear_field: usize,
    pub(crate) model_field: usize,
    pub(crate) clear: l::Id,
    pub(crate) capture: l::Id,
    pub(crate) route: l::Id,
    pub(crate) render: l::Id,
    pub(crate) routing: Route,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Route {
    pub(crate) enum_type: l::Id,
    pub(crate) producer_host: l::Id,
    pub(crate) comparison_hosts: [l::Id; 2],
    pub(crate) filter: usize,
    pub(crate) write: l::Id,
    pub(crate) labels: [String; 2],
    /// In order: first true, second true, default.
    pub(crate) values: [u32; 3],
    pub(crate) comparisons: [l::Id; 2],
}

pub(crate) fn check(
    source: &l::Source,
    root: l::Id,
    action_tag: u32,
    targets: Targets,
    records: &RecordContext<'_>,
) -> Result<Sites> {
    if [targets.route, targets.render, targets.setter]
        .into_iter()
        .collect::<BTreeSet<_>>()
        .len()
        != 3
    {
        return Err(SHAPE.into());
    }
    let declaration = declared(source, root)?;
    let prefix = dispatch_prefix::check(source, declaration)?;
    let arm = prefix
        .arms
        .iter()
        .find(|arm| arm.tag == action_tag)
        .ok_or(SHAPE)?;
    let body = &declaration.body["Structured"];
    let scope = Scope::new(body)?;
    let dispatch = rows(&body["body"])?
        .iter()
        .find(|row| row["id"] == prefix.dispatch)
        .ok_or(SHAPE)?;
    let block = &dispatch["kind"]["Switch"]["branches"][arm.branch];
    let [
        live_option,
        none,
        write,
        dead_option,
        live_route,
        live_activation,
        live_capture,
        capture,
        reserve,
        call_route,
        dead_activation,
        dead_capture,
        dead_route,
        live_render,
        live_borrow,
        render_borrow,
        call_render,
        dead_borrow,
        dead_render,
        ret,
    ] = rows(block)?
    else {
        return Err(SHAPE.into());
    };

    let parent = prefix.receiver;
    let parent_ref = local_type(scope.slots, parent)?;
    let parent_ty = reference(parent_ref, "Mut", scope.bound)?;
    let parent_place = dereference(parent, parent_ref, parent_ty);
    let option = &none["kind"]["Assign"][0];
    let option_local = scope.local(option)?;
    let option_id = l::option_schema::identify(source)?.ok_or(SHAPE)?;
    let u32_ty = tag(json!({"Scalar":{"Integer":{"Unsigned":"U32"}}}));
    let option_ty = tag(
        json!({"Adt":{"id":option_id,"builtin":null,"generics":arguments(json!([]),json!([u32_ty]))}}),
    );
    if none["kind"] != assign(option, &aggregate(&option_ty, Some(0))) || option["ty"] != option_ty
    {
        return Err(SHAPE.into());
    }
    let field_place = &write["kind"]["Assign"][0];
    let clear_field = field(field_place, &parent_place)?;
    if record_field(source, parent_ty, clear_field)? != option_ty
        || field_place["ty"] != option_ty
        || write["kind"] != assign(field_place, &use_operand(moved(option)))
    {
        return Err(SHAPE.into());
    }

    let (captured, model_place, pointer) = borrow(capture, "Mut")?;
    let captured_local = scope.local(captured)?;
    let model_field = field(model_place, &parent_place)?;
    let model_ty = &model_place["ty"];
    record(source, model_ty)?;
    if model_field == clear_field
        || record_field(source, parent_ty, model_field)? != *model_ty
        || reference(&captured["ty"], "Mut", scope.bound)? != model_ty
        || *pointer != thin(scope.unit()?)
    {
        return Err(SHAPE.into());
    }
    let route_loan = scope.reborrow(
        reserve,
        "TwoPhaseMut",
        "Mut",
        &dereference(captured_local, &captured["ty"], model_ty),
        model_ty,
    )?;
    let route_result = scope.call(call_route, targets.route, &[moved(route_loan)])?;
    let render_loan =
        scope.reborrow(render_borrow, "Shared", "Shared", &parent_place, parent_ty)?;
    let bool_ty = tag(json!({"Scalar":"Bool"}));
    let render_result = scope.call(
        call_render,
        targets.render,
        &[
            moved(render_loan),
            json!({"Const":tag(json!({"kind":{"Bool":false},"ty":bool_ty}))}),
        ],
    )?;
    for row in [call_route, call_render] {
        ends(
            &row["kind"]["Call"]["on_unwind"],
            &[3, 2, parent],
            "UnwindResume",
        )?;
    }
    let route_decl = callable(source, targets.route, model_ty, "Mut", &[], scope.unit()?)?;
    callable(
        source,
        targets.render,
        parent_ty,
        "Shared",
        &[&bool_ty],
        scope.unit()?,
    )?;
    let loan = scope.local(route_loan)?;
    let readonly = scope.local(render_loan)?;
    let roles = [
        option_local,
        route_result,
        loan,
        captured_local,
        render_result,
        readonly,
    ];
    if roles.iter().any(|id| *id <= 3)
        || roles.iter().copied().collect::<BTreeSet<_>>().len() != roles.len()
        || roles
            .iter()
            .any(|id| mentions_outside(&body["body"], block, *id))
        || ret["kind"]
            != assign(
                &local_place(0, scope.unit()?),
                &aggregate(scope.unit()?, None),
            )
    {
        return Err(SHAPE.into());
    }
    check_lifetimes([
        (live_option, dead_option, option_local),
        (live_route, dead_route, route_result),
        (live_activation, dead_activation, loan),
        (live_capture, dead_capture, captured_local),
        (live_render, dead_render, render_result),
        (live_borrow, dead_borrow, readonly),
    ])?;

    Ok(Sites {
        arm: arm.branch,
        clear_field,
        model_field,
        clear: id(write)?,
        capture: id(capture)?,
        route: id(call_route)?,
        render: id(call_render)?,
        routing: check_route(source, route_decl, targets.setter, records)?,
    })
}

fn check_route(
    source: &l::Source,
    route: &l::Declaration,
    setter: l::Id,
    records: &RecordContext<'_>,
) -> Result<Route> {
    let raw = &route.body["Structured"];
    let scope = Scope::new(raw)?;
    let l::Body::Structured(body) =
        serde_json::from_value(route.body.clone()).map_err(|_| SHAPE)?
    else {
        return Err(SHAPE.into());
    };
    let contract = host_window::Contract::discover(source, &body, records)?.ok_or(SHAPE)?;
    let plan = contract.verify_body(
        &body,
        &route.body,
        records,
        &vectors::index::Plan::default(),
    )?;
    if plan.host_targets.len() != 3 || plan.call_unwinds.len() != 4 {
        return Err(SHAPE.into());
    }
    let steps = rows(&raw["body"])?;
    let [
        _,
        _,
        producer,
        _,
        _,
        _,
        _,
        view,
        _,
        _,
        _,
        _,
        _,
        _,
        _,
        _,
        literal1,
        _,
        compare1,
        first_switch,
        _,
        _,
        _,
        _,
        borrow_model,
        _,
        copy_filter,
        setter_call,
        _,
        _,
        _,
        ret,
        _,
        _,
        drop_text,
        _,
        _,
        end,
    ] = steps
    else {
        return Err(SHAPE.into());
    };
    let (first_success, on_false) = boolean_arms(first_switch, &compare1["kind"]["Call"]["dest"])?;
    let [
        _,
        _,
        _,
        _,
        _,
        _,
        _,
        _,
        literal2,
        _,
        compare2,
        second_switch,
        _,
    ] = rows(on_false)?
    else {
        return Err(SHAPE.into());
    };
    let (second_success, neither) = boolean_arms(second_switch, &compare2["kind"]["Call"]["dest"])?;
    let witness_at = |block: &l::Block, position: usize, role| {
        matches!(&block.statements.get(position).ok_or(SHAPE)?.kind, l::StatementKind::Call(call)
            if match role {
                "compare" => plan.allows_comparison(call),
                "hash" => plan.host_targets.contains_key(&std::ptr::from_ref(call)) && !plan.allows_comparison(call),
                _ => plan.allows_unwind(call),
            }).then_some(()).ok_or(SHAPE)
    };
    witness_at(&body.body, 2, "hash")?;
    witness_at(&body.body, 18, "compare")?;
    witness_at(&body.body, 27, "setter")?;
    let l::StatementKind::Switch(choice) = &body.body.statements[19].kind else {
        return Err(SHAPE.into());
    };
    witness_at(&choice.branches[1], 10, "compare")?;
    if !plan.allows_drop(&body.body.statements[34])
        || !matches!(end["kind"].as_str(), Some("Return"))
    {
        return Err(SHAPE.into());
    }
    let labels = [
        literal_value(literal1, records)?.to_owned(),
        literal_value(literal2, records)?.to_owned(),
    ];

    let storage = &copy_filter["kind"]["Assign"][0];
    let selection = &copy_filter["kind"]["Assign"][1]["Use"][0]["Copy"][0];
    let enum_ty = &selection["ty"];
    let parsed = parse_type(enum_ty)?;
    let l::Type::Adt(adt) = parsed.get() else {
        return Err(SHAPE.into());
    };
    let enums = fieldless_enums::Enums::identify(source);
    scope.local(storage)?;
    scope.local(selection)?;
    check_enum_copy(copy_filter, storage, selection, &enums)?;
    let outcomes = [first_success, second_success, neither];
    let values = outcomes.map(|branch| {
        let [_, _, _, assignment] = rows(branch)? else {
            return Err(SHAPE.into());
        };
        let variant = id_value(&assignment["kind"]["Assign"][1]["Aggregate"][0]["Adt"][1])?;
        if assignment["kind"] != assign(selection, &aggregate(enum_ty, Some(variant))) {
            return Err(SHAPE.into());
        }
        enums.constructor_tag(adt, variant)
    });
    let [first, second, fallback] = values;
    let values = [first?, second?, fallback?];

    let model_ref = local_type(scope.slots, 1)?;
    let model_ty = reference(model_ref, "Mut", scope.bound)?;
    let loan = scope.reborrow(
        borrow_model,
        "TwoPhaseMut",
        "Mut",
        &dereference(1, model_ref, model_ty),
        model_ty,
    )?;
    scope.call(setter_call, setter, &[moved(loan), moved(storage)])?;
    let setter = callable(source, setter, model_ty, "Mut", &[enum_ty], scope.unit()?)?;
    let (filter, write) = check_setter(source, setter, enum_ty, &enums)?;
    if ret["kind"]
        != assign(
            &local_place(0, scope.unit()?),
            &aggregate(scope.unit()?, None),
        )
    {
        return Err(SHAPE.into());
    }
    check_route_storage(
        &scope,
        steps,
        rows(on_false)?,
        [first_success, second_success, neither],
    )?;
    check_route_cleanup(
        source,
        records,
        producer,
        drop_text,
        [view, compare1, compare2, setter_call],
    )?;
    let authorized = |block: &l::Block, position: usize| {
        let l::StatementKind::Call(call) = &block.statements[position].kind else {
            return Err(SHAPE);
        };
        plan.host_targets
            .get(&std::ptr::from_ref(call))
            .copied()
            .ok_or(SHAPE)
    };
    Ok(Route {
        enum_type: adt.id,
        producer_host: authorized(&body.body, 2)?,
        comparison_hosts: [
            authorized(&body.body, 18)?,
            authorized(&choice.branches[1], 10)?,
        ],
        filter,
        write,
        labels,
        values,
        comparisons: [id(compare1)?, id(compare2)?],
    })
}

fn check_route_storage(
    scope: &Scope<'_>,
    steps: &[Value],
    on_false: &[Value],
    outcomes: [&Value; 3],
) -> Result<()> {
    let local = |step: &Value, pointer: &str| scope.local(step.pointer(pointer).ok_or(SHAPE)?);
    let build_comparison = |rows: &[Value], start: usize| -> Result<([l::Id; 3], l::Id)> {
        let first = local(&rows[start + 2], "/kind/Assign/0")?;
        let right = local(&rows[start + 6], "/kind/Assign/0")?;
        let literal = local(&rows[start + 5], "/kind/Assign/0")?;
        let condition = local(&rows[start + 7], "/kind/Call/dest")?;
        for (position, id) in [(0, condition), (1, first), (3, right), (4, literal)] {
            if rows[start + position]["kind"] != json!({"StorageLive":id}) {
                return Err(SHAPE.into());
            }
        }
        Ok(([literal, right, first], condition))
    };
    let (first_loans, first_condition) = build_comparison(steps, 11)?;
    let (second_loans, second_condition) = build_comparison(on_false, 3)?;
    let retirement = |block: &[Value], locals: &[l::Id]| {
        block
            .iter()
            .zip(locals)
            .all(|(row, id)| row["kind"] == json!({"StorageDead":id}))
    };
    if !retirement(on_false, &first_loans)
        || !retirement(rows(outcomes[0])?, &first_loans)
        || !retirement(rows(outcomes[1])?, &second_loans)
        || !retirement(rows(outcomes[2])?, &second_loans)
        || !retirement(&on_false[12..], &[second_condition])
        || !retirement(&steps[20..], &[first_condition])
    {
        return Err(SHAPE.into());
    }

    let owner = local(&steps[2], "/kind/Call/dest")?;
    let text = local(&steps[7], "/kind/Call/dest")?;
    let text_loan = local(&steps[6], "/kind/Assign/0")?;
    let selected = local(&steps[26], "/kind/Assign/1/Use/0/Copy/0")?;
    let setter_unit = local(&steps[27], "/kind/Call/dest")?;
    let setter_loan = local(&steps[24], "/kind/Assign/0")?;
    let copied = local(&steps[26], "/kind/Assign/0")?;
    check_lifetimes([
        (&steps[1], &steps[35], owner),
        (&steps[4], &steps[33], text),
        (&steps[5], &steps[8], text_loan),
        (&steps[10], &steps[32], selected),
        (&steps[22], &steps[30], setter_unit),
        (&steps[23], &steps[29], setter_loan),
        (&steps[25], &steps[28], copied),
    ])?;
    let roles = [
        owner,
        text,
        text_loan,
        selected,
        setter_unit,
        setter_loan,
        copied,
        first_condition,
        second_condition,
    ];
    let mut distinct = BTreeSet::new();
    if roles
        .into_iter()
        .chain(first_loans)
        .chain(second_loans)
        .any(|id| id < 2 || !distinct.insert(id))
        || steps[0]["kind"] != json!({"StorageLive":0})
        || steps[36]["kind"] != json!({"StorageDead":1})
    {
        return Err(SHAPE.into());
    }
    for (position, row, pointer) in [
        (3, 2, "/kind/Call/dest"),
        (9, 7, "/kind/Call/dest"),
        (21, 26, "/kind/Assign/1/Use/0/Copy/0"),
    ] {
        if steps[position]["kind"]
            != json!({"Borrowck":{"FakeRead":steps[row].pointer(pointer).ok_or(SHAPE)?}})
        {
            return Err(SHAPE.into());
        }
    }
    Ok(())
}

fn check_route_cleanup(
    source: &l::Source,
    records: &RecordContext<'_>,
    producer: &Value,
    dropped: &Value,
    releases: [&Value; 4],
) -> Result<()> {
    let text = &producer["kind"]["Call"]["dest"];
    ends(&producer["kind"]["Call"]["on_unwind"], &[1], "UnwindResume")?;
    let panic = l::generated_destruct::panic_in_cleanup(source)?.ok_or(SHAPE)?;
    let terminal = json!({"UnwindTerminate":["InCleanup",{"id":panic,"generics":arguments(json!([]),json!([]))}]});
    let drop = &dropped["kind"]["Drop"];
    let glue = records.owned_text.standard_destructor(source)?;
    let mut prior = None;
    for row in releases {
        let [released, dead, exit] = rows(&row["kind"]["Call"]["on_unwind"])? else {
            return Err(SHAPE.into());
        };
        let release = &released["kind"]["Drop"];
        if release["place"] != *text
            || release["fn_ptr"]["kind"]["Fun"] != glue
            || dead["kind"] != json!({"StorageDead":1})
            || exit["kind"] != "UnwindResume"
            || prior
                .replace(&release["fn_ptr"])
                .is_some_and(|ptr| ptr != &release["fn_ptr"])
        {
            return Err(SHAPE.into());
        }
        ends(&release["on_unwind"], &[1], terminal.clone())?;
    }
    if drop["place"] != *text {
        return Err(SHAPE.into());
    }
    ends(&drop["on_unwind"], &[1], "UnwindResume")
}

pub(super) fn check_setter(
    source: &l::Source,
    setter: &l::Declaration,
    ty: &Value,
    enums: &fieldless_enums::Enums,
) -> Result<(usize, l::Id)> {
    let body = &setter.body["Structured"];
    let scope = Scope::new(body)?;
    let [
        live_result,
        live_value,
        copy,
        write,
        dead_value,
        result,
        dead_filter,
        dead_model,
        end,
    ] = rows(&body["body"])?
    else {
        return Err(SHAPE.into());
    };
    let input = local_place(2, local_type(scope.slots, 2)?);
    let temp = &copy["kind"]["Assign"][0];
    let temp_id = scope.local(temp)?;
    let model_ref = local_type(scope.slots, 1)?;
    let model = reference(model_ref, "Mut", scope.bound)?;
    let base = dereference(1, model_ref, model);
    let place = &write["kind"]["Assign"][0];
    let index = field(place, &base)?;
    if body["locals"]["arg_count"] != 2
        || temp_id <= 2
        || input["ty"] != *ty
        || place["ty"] != *ty
        || record_field(source, model, index)? != *ty
        || write["kind"] != assign(place, &use_operand(moved(temp)))
        || result["kind"]
            != assign(
                &local_place(0, scope.unit()?),
                &aggregate(scope.unit()?, None),
            )
        || live_result["kind"] != json!({"StorageLive":0})
        || dead_filter["kind"] != json!({"StorageDead":2})
        || dead_model["kind"] != json!({"StorageDead":1})
        || end["kind"] != "Return"
    {
        return Err(SHAPE.into());
    }
    check_enum_copy(copy, temp, &input, enums)?;
    check_lifetimes([(live_value, dead_value, temp_id)])?;
    Ok((index, id(write)?))
}

fn check_enum_copy(
    row: &Value,
    destination: &Value,
    source: &Value,
    enums: &fieldless_enums::Enums,
) -> Result<()> {
    let witness = &row["kind"]["Assign"][1]["Use"][0]["Copy"][1];
    enums.require_copy_operand(parse_type(&source["ty"])?.get(), witness)?;
    if destination["ty"] != source["ty"]
        || row["kind"] != assign(destination, &use_operand(json!({"Copy":[source,witness]})))
    {
        return Err(SHAPE.into());
    }
    Ok(())
}

fn literal_value<'a>(row: &Value, records: &RecordContext<'a>) -> Result<&'a str> {
    let l::StatementKind::Assign(_, l::Rvalue::Ref(b)) = typed_statement(row)?.kind else {
        return Err(SHAPE.into());
    };
    promoted_str::literal(&b, records)
}

fn rows(block: &Value) -> Result<&[Value]> {
    block["statements"]
        .as_array()
        .map(Vec::as_slice)
        .ok_or(SHAPE.into())
}

fn ends(block: &Value, remaining: &[l::Id], terminal: impl Into<Value>) -> Result<()> {
    let steps = rows(block)?;
    let terminal = terminal.into();
    if steps.len() != remaining.len() + 1
        || steps.last().is_none_or(|x| x["kind"] != terminal)
        || !steps
            .iter()
            .zip(remaining)
            .all(|(row, id)| row["kind"] == json!({"StorageDead":id}))
    {
        return Err(SHAPE.into());
    }
    Ok(())
}

fn mentions_outside(value: &Value, selected: &Value, local: l::Id) -> bool {
    if std::ptr::eq(value, selected) {
        return false;
    }
    match value {
        Value::Object(fields) => {
            value
                .get("Local")
                .or_else(|| value.get("StorageLive"))
                .or_else(|| value.get("StorageDead"))
                == Some(&json!(local))
                || fields
                    .values()
                    .any(|x| mentions_outside(x, selected, local))
        }
        Value::Array(items) => items.iter().any(|x| mentions_outside(x, selected, local)),
        _ => false,
    }
}

fn check_lifetimes<const N: usize>(sites: [(&Value, &Value, l::Id); N]) -> Result<()> {
    if sites.iter().any(|(live, dead, id)| {
        live["kind"] != json!({"StorageLive":id}) || dead["kind"] != json!({"StorageDead":id})
    }) {
        return Err(SHAPE.into());
    }
    Ok(())
}

fn boolean_arms<'a>(row: &'a Value, condition: &Value) -> Result<(&'a Value, &'a Value)> {
    let b = &row["kind"]["Switch"];
    let Some([on_true, on_false]) = b["branches"].as_array().map(Vec::as_slice) else {
        return Err(SHAPE.into());
    };
    let boolean = tag(json!({"Scalar":"Bool"}));
    if condition["ty"] != boolean
        || b["data"]
            != json!({
                "scrutinee":{"Value":moved(condition)},
                "branches":[[tag(json!({"kind":{"Bool":false},"ty":boolean})),1]],
                "fallback":0
            })
    {
        return Err(SHAPE.into());
    }
    Ok((on_true, on_false))
}

struct Scope<'a> {
    slots: &'a [Value],
    bound: u64,
}
impl<'a> Scope<'a> {
    fn new(body: &'a Value) -> Result<Self> {
        Ok(Self {
            slots: body["locals"]["locals"].as_array().ok_or(SHAPE)?,
            bound: body["bound_body_regions"].as_u64().ok_or(SHAPE)?,
        })
    }
    fn local(&self, place: &Value) -> Result<l::Id> {
        check_local(self.slots, place)
    }
    fn unit(&self) -> Result<&'a Value> {
        let unit = local_type(self.slots, 0)?;
        if !unit_type(unit) {
            return Err(SHAPE.into());
        }
        Ok(unit)
    }
    fn reborrow<'b>(
        &self,
        row: &'b Value,
        kind: &str,
        mode: &str,
        from: &Value,
        referent: &Value,
    ) -> Result<&'b Value> {
        let (dest, place, pointer) = borrow(row, kind)?;
        self.local(dest)?;
        if reference(&dest["ty"], mode, self.bound)? != referent
            || place != from
            || *pointer != thin(self.unit()?)
        {
            return Err(SHAPE.into());
        }
        Ok(dest)
    }
    fn call(&self, row: &Value, target: l::Id, args: &[Value]) -> Result<l::Id> {
        let call = typed_call(row)?;
        let raw = &row["kind"]["Call"];
        if host_window::target(&call) != target
            || !host_window::call_arguments(&call, 1, self.bound)
            || raw["dest"]["ty"] != *self.unit()?
            || raw["call"]["args"] != json!(args)
        {
            return Err(SHAPE.into());
        }
        self.local(&raw["dest"])
    }
}

fn callable<'a>(
    source: &'a l::Source,
    id: l::Id,
    first: &Value,
    mode: &str,
    rest: &[&Value],
    unit: &Value,
) -> Result<&'a l::Declaration> {
    let decl = declared(source, id)?;
    let first = tag(json!({"Ref":[{"Var":{"Free":0}},first,mode]}));
    let inputs: Vec<_> = std::iter::once(&first)
        .chain(rest.iter().copied())
        .collect();
    let binder = parameters(
        json!([{"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true}]),
    );
    if decl.src != "Normal"
        || !decl.item_meta.is_local
        || decl.item_meta.is_extern
        || decl.item_meta.opacity != "Transparent"
        || decl.body.get("Structured").is_none()
        || serde_json::to_value(&decl.generics).ok() != Some(binder)
        || decl.signature
            != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,
            "inputs":inputs,"output":unit})
    {
        return Err(SHAPE.into());
    }
    Ok(decl)
}

fn id(row: &Value) -> Result<l::Id> {
    id_value(&row["id"])
}
fn id_value(value: &Value) -> Result<l::Id> {
    value.as_u64().map(|n| n as l::Id).ok_or(SHAPE.into())
}
fn moved(place: &Value) -> Value {
    json!({"Move":place})
}
fn use_operand(operand: Value) -> Value {
    json!({"Use":[operand,"Yes"]})
}
fn assign(place: &Value, value: &Value) -> Value {
    json!({"Assign":[place,value]})
}
fn aggregate(ty: &Value, variant: Option<l::Id>) -> Value {
    json!({"Aggregate":[{"Adt":[ty["Untagged"]["Adt"],variant,null]},[]]})
}
fn field(place: &Value, base: &Value) -> Result<usize> {
    let index = id_value(&place["kind"]["Projection"][1]["Field"][1])?;
    if place["kind"] != json!({"Projection":[base,{"Field":[null,index]}]}) {
        return Err(SHAPE.into());
    }
    Ok(index)
}

#[cfg(test)]
mod tests;
