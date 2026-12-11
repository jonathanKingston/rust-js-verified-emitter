//! The full source control and projections around a checked fresh-record save.
//! Snapshot's body and the renderer remain independently admitted.
use super::*;
use crate::scalar_core::{fresh_host_records, readonly_host_leaf};

const APPLY: &str = "save/render requires an original Bool branch, scoped save, and fresh ordered render projections";

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Projection {
    pub(crate) field: usize,
    pub(crate) capture: l::Id,
    pub(crate) forward: l::Id,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Sites {
    pub(crate) branch: l::Id,
    pub(crate) key: String,
    pub(crate) save_model: Projection,
    pub(crate) write: fresh_host_records::Witness,
    pub(crate) render_model: Projection,
    pub(crate) render_editing: Projection,
    pub(crate) render_function: l::Id,
    pub(crate) render_call: l::Id,
}

pub(crate) fn bind(
    source: &l::Source,
    caller: l::Id,
    renderer: l::Id,
    records: &RecordContext<'_>,
    authorize: impl FnOnce(&l::Declaration, l::Id) -> Result<fresh_host_records::Witness>,
) -> Result<Sites> {
    source.translated.pointer_width()?;
    let declaration = declared(source, caller)?;
    let raw = &declaration.body["Structured"];
    let scope = Scope::new(raw)?;
    let unit = scope.unit()?;
    let parent = local_type(scope.slots, 1)?;
    let parent_ty = reference(parent, "Shared", scope.bound)?;
    let boolean = tag(json!({"Scalar":"Bool"}));
    if raw["locals"]["arg_count"] != 2 || local_type(scope.slots, 2)? != &boolean {
        return Err(APPLY.into());
    }
    callable(source, caller, parent_ty, "Shared", &[&boolean], unit)?;
    let parent_place = dereference(1, parent, parent_ty);
    let [
        live_result,
        live_saved,
        test,
        branch,
        dead_saved,
        live_render,
        live_model_arg,
        live_model,
        render_model,
        model_arg,
        live_editing_arg,
        live_editing,
        render_editing,
        editing_arg,
        render_call,
        dead_editing_arg,
        dead_model_arg,
        dead_editing,
        dead_model,
        dead_render,
        assign_unit,
        dead_save_parameter,
        dead_parent,
        end,
    ] = rows(&raw["body"])?
    else {
        return Err(APPLY.into());
    };

    let condition = &test["kind"]["Assign"][0];
    let condition_id = scope.local(condition)?;
    let input = local_place(2, &boolean);
    let copy = readonly_host_leaf::copy_bool(source)?;
    if condition["ty"] != boolean
        || test["kind"] != assign(condition, &use_operand(json!({"Copy":[input,copy]})))
        || live_result["kind"] != json!({"StorageLive":0})
        || assign_unit["kind"] != assign(&local_place(0, unit), &aggregate(unit, None))
        || dead_save_parameter["kind"] != json!({"StorageDead":2})
        || dead_parent["kind"] != json!({"StorageDead":1})
        || end["kind"] != "Return"
    {
        return Err(APPLY.into());
    }
    let (on_save, skip_save) = boolean_arms(branch, condition)?;
    if !rows(skip_save)?.is_empty() {
        return Err(APPLY.into());
    }
    let [
        live_write,
        live_key_arg,
        live_key,
        key,
        key_arg,
        live_snapshot_arg,
        live_snapshot_ref,
        live_snapshot,
        live_save_arg,
        live_save_model,
        save_model,
        save_arg,
        snapshot_call,
        dead_save_arg,
        snapshot_ref,
        snapshot_arg,
        host_write,
        dead_snapshot_arg,
        dead_key_arg,
        snapshot_drop,
        dead_save_model,
        dead_snapshot,
        dead_snapshot_ref,
        dead_key,
        dead_write,
    ] = rows(on_save)?
    else {
        return Err(APPLY.into());
    };
    let write = authorize(declaration, id(host_write)?)?;
    if [caller, renderer, write.producer, write.host]
        .into_iter()
        .collect::<BTreeSet<_>>()
        .len()
        != 4
        || write.producer_call != id(snapshot_call)?
        || write.normal_drop != id(snapshot_drop)?
        || write.owner_end != id(dead_snapshot)?
    {
        return Err(APPLY.into());
    }
    let key_text = literal_value(key, records)?;
    let key_owner = scope.local(&key["kind"]["Assign"][0])?;
    let key_passed = scope.local(&key_arg["kind"]["Assign"][0])?;
    let snapshot_ref_id = scope.local(&snapshot_ref["kind"]["Assign"][0])?;
    let snapshot_arg_id = scope.local(&snapshot_arg["kind"]["Assign"][0])?;
    let write_id = scope.local(&host_write["kind"]["Call"]["dest"])?;
    if (key_passed, snapshot_ref_id, snapshot_arg_id) != (write.key, write.loan, write.forwarded) {
        return Err(APPLY.into());
    }

    let save = Captured::check(source, &scope, &parent_place, save_model, save_arg)?;
    let for_render = Captured::check(source, &scope, &parent_place, render_model, model_arg)?;
    let editing = Captured::check(source, &scope, &parent_place, render_editing, editing_arg)?;
    if save.place.field != for_render.place.field
        || save.referent != for_render.referent
        || for_render.place.field == editing.place.field
    {
        return Err(APPLY.into());
    }
    record(source, save.referent)?;
    check_editing(source, editing.referent)?;

    let snapshot_ty = &snapshot_call["kind"]["Call"]["dest"]["ty"];
    let snapshot_id = check_call(
        &scope,
        snapshot_call,
        write.producer,
        &[save.argument],
        1,
        snapshot_ty,
    )?;
    if snapshot_id != write.owner || snapshot_ty["Untagged"]["Adt"]["id"] != write.nominal {
        return Err(APPLY.into());
    }
    callable(
        source,
        write.producer,
        save.referent,
        "Shared",
        &[],
        snapshot_ty,
    )?;
    ends(
        &snapshot_call["kind"]["Call"]["on_unwind"],
        &[2, 1],
        "UnwindResume",
    )?;

    let render_id = check_call(
        &scope,
        render_call,
        renderer,
        &[for_render.argument, editing.argument],
        2,
        unit,
    )?;
    check_renderer(
        source,
        renderer,
        for_render.referent,
        editing.referent,
        unit,
    )?;
    ends(
        &render_call["kind"]["Call"]["on_unwind"],
        &[2, 1],
        "UnwindResume",
    )?;

    let save_ids = [
        write_id,
        key_passed,
        key_owner,
        snapshot_arg_id,
        snapshot_ref_id,
        snapshot_id,
        save.reserved,
        save.loan,
    ];
    let render_ids = [
        render_id,
        for_render.reserved,
        for_render.loan,
        editing.reserved,
        editing.loan,
    ];
    let roles = save_ids.into_iter().chain(render_ids).chain([condition_id]);
    let mut seen = BTreeSet::new();
    if roles.into_iter().any(|id| id <= 2 || !seen.insert(id)) {
        return Err(APPLY.into());
    }
    check_lifetimes([
        (live_saved, dead_saved, condition_id),
        (live_write, dead_write, write_id),
        (live_key_arg, dead_key_arg, key_passed),
        (live_key, dead_key, key_owner),
        (live_snapshot_arg, dead_snapshot_arg, snapshot_arg_id),
        (live_snapshot_ref, dead_snapshot_ref, snapshot_ref_id),
        (live_snapshot, dead_snapshot, snapshot_id),
        (live_save_arg, dead_save_arg, save.loan),
        (live_save_model, dead_save_model, save.reserved),
        (live_render, dead_render, render_id),
        (live_model_arg, dead_model_arg, for_render.loan),
        (live_model, dead_model, for_render.reserved),
        (live_editing_arg, dead_editing_arg, editing.loan),
        (live_editing, dead_editing, editing.reserved),
    ])?;

    let witnessed_ids = [
        id(branch)?,
        save.place.capture,
        save.place.forward,
        write.producer_call,
        write.call,
        for_render.place.capture,
        for_render.place.forward,
        editing.place.capture,
        editing.place.forward,
        id(render_call)?,
    ];
    let mut counts = std::collections::BTreeMap::new();
    super::super::schedule::count_statement_ids(&raw["body"], &mut counts);
    if witnessed_ids
        .into_iter()
        .any(|id| counts.get(&(id as u64)) != Some(&1))
    {
        return Err(APPLY.into());
    }
    Ok(Sites {
        branch: id(branch)?,
        key: key_text.into(),
        save_model: save.place,
        write,
        render_model: for_render.place,
        render_editing: editing.place,
        render_function: renderer,
        render_call: id(render_call)?,
    })
}

struct Captured<'a> {
    place: Projection,
    referent: &'a Value,
    argument: &'a Value,
    reserved: l::Id,
    loan: l::Id,
}

impl<'a> Captured<'a> {
    fn check(
        source: &l::Source,
        scope: &Scope<'_>,
        root: &Value,
        reserve: &'a Value,
        forward: &'a Value,
    ) -> Result<Self> {
        let (slot, place, metadata) = borrow(reserve, "Shared")?;
        let reserved = scope.local(slot)?;
        let field = field(place, root)?;
        let referent = &place["ty"];
        if *referent != record_field(source, &root["ty"], field)?
            || reference(&slot["ty"], "Shared", scope.bound)? != referent
            || *metadata != thin(scope.unit()?)
        {
            return Err(APPLY.into());
        }
        let argument = scope.reborrow(
            forward,
            "Shared",
            "Shared",
            &dereference(reserved, &slot["ty"], referent),
            referent,
        )?;
        let loan = scope.local(argument)?;
        if argument["ty"] == slot["ty"] {
            return Err(APPLY.into());
        }
        Ok(Self {
            place: Projection {
                field,
                capture: id(reserve)?,
                forward: id(forward)?,
            },
            referent,
            argument,
            reserved,
            loan,
        })
    }
}

fn check_editing(source: &l::Source, ty: &Value) -> Result<()> {
    let option = l::option_schema::identify(source)?.ok_or(APPLY)?;
    let u32_ty = tag(json!({"Scalar":{"Integer":{"Unsigned":"U32"}}}));
    if *ty
        != tag(
            json!({"Adt":{"id":option,"builtin":null,"generics":arguments(json!([]),json!([u32_ty]))}}),
        )
    {
        return Err(APPLY.into());
    }
    Ok(())
}

fn check_call(
    scope: &Scope<'_>,
    row: &Value,
    target: l::Id,
    operands: &[&Value],
    regions: usize,
    result: &Value,
) -> Result<l::Id> {
    let call = typed_call(row)?;
    let raw = &row["kind"]["Call"];
    if host_window::target(&call) != target
        || !host_window::call_arguments(&call, regions, scope.bound)
        || raw["dest"]["ty"] != *result
        || raw["call"]["args"] != Value::Array(operands.iter().map(|p| moved(p)).collect())
    {
        return Err(APPLY.into());
    }
    let actual_regions = raw["call"]["func"]["Regular"]["generics"]["regions"]
        .as_array()
        .ok_or(APPLY)?;
    if actual_regions.len() == 2 && actual_regions[0] == actual_regions[1] {
        return Err(APPLY.into());
    }
    scope.local(&raw["dest"])
}

fn check_renderer(
    source: &l::Source,
    renderer: l::Id,
    model: &Value,
    edit: &Value,
    unit: &Value,
) -> Result<()> {
    let decl = declared(source, renderer)?;
    let inputs = [model, edit]
        .into_iter()
        .enumerate()
        .map(|(id, ty)| tag(json!({"Ref":[{"Var":{"Free":id}},ty,"Shared"]})))
        .collect::<Vec<_>>();
    if decl.src != "Normal"
        || !decl.item_meta.is_local
        || decl.item_meta.is_extern
        || decl.item_meta.opacity != "Transparent"
        || decl.body.get("Structured").is_none()
        || serde_json::to_value(&decl.generics).ok() != Some(two_late_bound_regions())
        || decl.signature
            != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,
            "inputs":inputs,"output":unit})
    {
        return Err(APPLY.into());
    }
    Ok(())
}
