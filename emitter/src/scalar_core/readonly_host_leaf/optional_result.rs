//! Exact source witness for a shared host leaf's zero-sentinel result helper.
use super::*;
use crate::option_bindings::{NONE_TAG, SOME_TAG};

const REFUSAL: &str = "readonly leaf requires the exact local zero-sentinel result constructor";

pub(super) fn check_call(
    source: &l::Source,
    locals: &Locals<'_>,
    call: &l::CallStatement,
    host_out: l::Id,
    copy: &Value,
) -> Result<l::Id> {
    let output = locals.optional_return.ok_or(REFUSAL)?;
    let l::Function::Regular(function) = &call.call.func;
    let l::FunctionKind::Fun(helper) = function.kind;
    if call.call.safety != "Inherit"
        || function.generics.len() != 4
        || !["regions", "types", "const_generics", "trait_refs"]
            .iter()
            .all(|key| function.generics.get(*key).is_some_and(Vec::is_empty))
        || !matches!(call.call.args.as_slice(), [l::Operand::Move(value)]
            if locals.check_place(value, host_out) == Ok(U32))
        || locals.check_place(&call.dest, 0)? != Type::Value(Base::OptionalRecord(output.record))
        || !argument_tail(&call.on_unwind.statements, locals.arguments, true)
    {
        return Err(REFUSAL.into());
    }
    check_constructor(source, helper, output.ty, copy)
}

pub(super) fn check_constructor(
    source: &l::Source,
    helper: l::Id,
    optional_type: &l::Adt,
    copy: &Value,
) -> Result<l::Id> {
    let mut declarations = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|declaration| declaration.def_id == helper);
    let declaration = declarations.next().ok_or(REFUSAL)?;
    if declarations.next().is_some()
        || !declaration.item_meta.is_local
        || declaration.item_meta.is_extern
        || declaration.item_meta.attr_info.public
        || declaration.src != "Normal"
        || declaration.item_meta.opacity != "Transparent"
    {
        return Err(REFUSAL.into());
    }
    signature(declaration)?;
    check_binders(declaration, 0)?;
    let optional = json!({"Untagged":{"Adt":{
        "id":optional_type.id,"generics":optional_type.generics,"builtin":null
    }}});
    let u32_type = raw_u32();
    if declaration.signature["inputs"] != json!([u32_type])
        || declaration.signature["output"] != optional
        || !canonical_body(
            declaration,
            &optional,
            &optional_type.generics["types"][0],
            copy,
        )
    {
        return Err(REFUSAL.into());
    }
    Ok(helper)
}

fn kinds(block: &Value) -> Option<Vec<&Value>> {
    block["statements"]
        .as_array()?
        .iter()
        .map(|statement| statement.get("kind"))
        .collect()
}

fn canonical_body(
    declaration: &l::Declaration,
    optional: &Value,
    record: &Value,
    copy: &Value,
) -> bool {
    let body = &declaration.body["Structured"];
    let Some(statements) = kinds(&body["body"]) else {
        return false;
    };
    let [
        live_return,
        live_test,
        live_test_input,
        prepare_test,
        test,
        dispatch,
        dead_test_input,
        none,
        dead_test,
        dead_input,
        ret,
    ] = statements.as_slice()
    else {
        return false;
    };
    let u32_type = raw_u32();
    let bool_type = json!({"Untagged":{"Scalar":"Bool"}});
    let place = |id: usize, ty: &Value| json!({"kind":{"Local":id},"ty":ty});
    let raw_copy = |id| {
        json!({"Assign":[place(id, &u32_type),{
            "Use":[{"Copy":[place(1, &u32_type),copy]},"Yes"]
        }]})
    };
    let some = [
        json!({"StorageDead":3}),
        json!({"StorageLive":4}),
        json!({"StorageLive":5}),
        raw_copy(5),
        json!({"Assign":[place(4, record),{"Aggregate":[
            {"Adt":[record["Untagged"]["Adt"], null, null]}, [{"Move":place(5, &u32_type)}]
        ]}]}),
        json!({"StorageDead":5}),
        json!({"Assign":[place(0, optional),{"Aggregate":[
            {"Adt":[optional["Untagged"]["Adt"], SOME_TAG, null]}, [{"Move":place(4, record)}]
        ]}]}),
        json!({"StorageDead":4}),
        json!({"StorageDead":2}),
        json!({"StorageDead":1}),
        json!("Return"),
    ];
    let locals = [
        optional, &u32_type, &bool_type, &u32_type, record, &u32_type,
    ];
    let original_locals = body["locals"]["locals"].as_array();
    if body["bound_body_regions"] != 0
        || body["locals"]["arg_count"] != 1
        || original_locals.is_none_or(|original| {
            original.len() != locals.len()
                || original
                    .iter()
                    .zip(locals)
                    .enumerate()
                    .any(|(id, (entry, ty))| entry["index"] != id || entry["ty"] != *ty)
        })
        || **live_return != json!({"StorageLive":0})
        || **live_test != json!({"StorageLive":2})
        || **live_test_input != json!({"StorageLive":3})
        || **prepare_test != raw_copy(3)
        || **test
            != json!({"Assign":[place(2, &bool_type),{"BinaryOp":["Eq",
                {"Move":place(3, &u32_type)},
                {"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32","0"]}},"ty":u32_type}}}
            ]}]})
        || **dead_test_input != json!({"StorageDead":3})
        || **none
            != json!({"Assign":[place(0, optional),{"Aggregate":[
                {"Adt":[optional["Untagged"]["Adt"], NONE_TAG, null]}, []
            ]}]})
        || **dead_test != json!({"StorageDead":2})
        || **dead_input != json!({"StorageDead":1})
        || *ret != &json!("Return")
    {
        return false;
    }
    let switch = &dispatch["Switch"];
    let Some([zero, nonzero]) = switch["branches"].as_array().map(Vec::as_slice) else {
        return false;
    };
    dispatch.as_object().is_some_and(|fields| fields.len() == 1)
        && switch.as_object().is_some_and(|fields| fields.len() == 2)
        && switch["data"]
            == json!({
                "scrutinee":{"Value":{"Move":place(2, &bool_type)}},
                "branches":[[{"Untagged":{"kind":{"Bool":false},"ty":bool_type}},1]],
                "fallback":0
            })
        && kinds(zero).is_some_and(|arm| arm.is_empty())
        && kinds(nonzero).is_some_and(|arm| arm.into_iter().eq(some.iter()))
}
