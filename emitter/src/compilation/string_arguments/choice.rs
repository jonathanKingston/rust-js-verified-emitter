//! Select a shared slice by value. Both copy sites have their own inferred
//! regions, while the two inputs and the returned view share one signature binder.
use super::*;
use crate::scalar_core::readonly_host_leaf::copy_bool;
use core_ir::{BlockId, Edge};

const BAD_CHOICE: &str = "expected a closed shared string choice";

pub(super) fn lower(
    source: &l::Source,
    d: &l::Declaration,
    text: &mut Intrinsics,
) -> Result<Function> {
    let b = &d.body["Structured"];
    let slots = b["locals"]["locals"].as_array().ok_or(BAD_CHOICE)?;
    let steps = b["body"]["statements"].as_array().ok_or(BAD_CHOICE)?;
    if slots.len() != 5
        || steps.len() != 10
        || d.body.as_object().is_none_or(|v| v.len() != 1)
        || b["locals"]["arg_count"] != 3
        || b["bound_body_regions"] != 10
    {
        return Err(BAD_CHOICE.into());
    }
    let boolean = json!({"Untagged":{"Scalar":"Bool"}});
    let view = &slots[0]["ty"]["Untagged"]["Ref"][1];
    let id = view["Untagged"]["Adt"]["id"]
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or(BAD_CHOICE)?;
    text.standalone_text(source, id)?;
    let shared = |r: Value| json!({"Untagged":{"Ref":[r,view,"Shared"]}});
    let bound = shared(json!({"Var":{"Free":0}}));
    let local = |i: usize| slot(i, &slots[i]);
    let generics = serde_json::to_value(&d.generics).map_err(|_| BAD_CHOICE)?;
    let mut expected = nominals::binders(true);
    expected["regions"][0]["variance"] = json!("Invariant");
    // The region name is debug information. Identity is the bound index.
    let name = &generics["regions"][0]["name"];
    if !name.is_string() {
        return Err(BAD_CHOICE.into());
    }
    expected["regions"][0]["name"] = name.clone();
    if generics != expected
        || *view != json!({"Untagged":{"Adt":{"id":id,"generics":args(json!([])),"builtin":"Str"}}})
        || !slots.iter().enumerate().all(|(i, s)| {
            s["index"] == i
                && s["mutable"] == (i == 0 || i == 4)
                && s["borrowck_constraints"] == json!([])
                && s.get("drop_flag_for") == Some(&Value::Null)
        })
        || slots[0]["ty"] != shared(json!({"Body":1}))
        || slots[4]["ty"] != boolean
    {
        return Err(BAD_CHOICE.into());
    }
    let mut params = Vec::new();
    let mut inputs = Vec::new();
    let mut condition = None;
    let mut region = 2;
    for (i, s) in slots.iter().enumerate().take(4).skip(1) {
        if s["ty"] == boolean && condition.is_none() {
            condition = Some(i);
            params.push(Type::Bool);
            inputs.push(&boolean);
        } else if s["ty"] == shared(json!({"Body":region})) {
            region += 1;
            params.push(Type::Str);
            inputs.push(&bound);
        } else {
            return Err(BAD_CHOICE.into());
        }
    }
    let flag = condition.ok_or(BAD_CHOICE)?;
    let switch = &steps[3]["kind"]["Switch"];
    let Some([fallthrough, other]) = switch["branches"].as_array().map(Vec::as_slice) else {
        return Err(BAD_CHOICE.into());
    };
    let false_arm = other["statements"].as_array().ok_or(BAD_CHOICE)?;
    let mut ids = BTreeSet::new();
    let mut blocks = BTreeSet::new();
    if d.signature != nominals::signature(&inputs, &bound)
        || ![&b["body"], fallthrough, other]
            .iter()
            .all(|block| block["id"].as_u64().is_some_and(|id| blocks.insert(id)))
        || !steps
            .iter()
            .chain(false_arm)
            .all(|s| s["id"].as_u64().is_some_and(|id| ids.insert(id)))
        || steps[0]["kind"] != json!({"StorageLive":0})
        || steps[1]["kind"] != json!({"StorageLive":4})
        || steps[2]["kind"]
            != json!({"Assign":[local(4),{"Use":[{"Copy":[local(flag),copy_bool(source)?]},"Yes"]}]})
        || fallthrough["statements"] != json!([])
        || steps[3]["kind"]
            != json!({"Switch":{"data":{
            "scrutinee":{"Value":{"Move":local(4)}},
            "branches":[[{"Untagged":{"kind":{"Bool":false},"ty":boolean}},1]],"fallback":0
        },"branches":[fallthrough,other]}})
    {
        return Err(BAD_CHOICE.into());
    }
    let selected = |body: &[Value], inferred: u64| -> Result<usize> {
        let [assign, kill, third, second, first, ret] = body else {
            return Err(BAD_CHOICE.into());
        };
        let copy = &assign["kind"]["Assign"][1]["Use"][0]["Copy"];
        let i = copy[0]["kind"]["Local"]
            .as_u64()
            .and_then(|v| usize::try_from(v).ok())
            .ok_or(BAD_CHOICE)?;
        let witness = &copy[1];
        if !(1..=3).contains(&i)
            || i == flag
            || assign["kind"]
                != json!({"Assign":[local(0),{"Use":[{"Copy":[local(i),witness]},"Yes"]}]})
            || !shared_str_copy(source, witness, view, 10)
            || witness["Untagged"]["kind"]["TraitImpl"]["generics"]["regions"][0]
                != json!({"Body":inferred+1})
            || witness["Untagged"]["trait_decl_ref"]["generics"]["types"][0]
                != shared(json!({"Body":inferred}))
            || kill["kind"] != json!({"StorageDead":4})
            || third["kind"] != json!({"StorageDead":3})
            || second["kind"] != json!({"StorageDead":2})
            || first["kind"] != json!({"StorageDead":1})
            || ret["kind"] != "Return"
        {
            return Err(BAD_CHOICE.into());
        }
        Ok(i - 1)
    };
    project(
        params,
        flag - 1,
        selected(&steps[4..], 5)?,
        selected(false_arm, 8)?,
    )
}

/// Both frontends have already established a shared immutable view. The
/// JS boundary exposes its contents without exposing a borrowed reference.
pub(crate) fn project(params: Vec<Type>, flag: usize, yes: usize, no: usize) -> Result<Function> {
    if params.len() != 3
        || params.iter().filter(|&&ty| ty == Type::Str).count() != 2
        || params.get(flag) != Some(&Type::Bool)
        || params.get(yes) != Some(&Type::Str)
        || params.get(no) != Some(&Type::Str)
    {
        return Err(BAD_CHOICE.into());
    }
    let edge = |position| Edge {
        target: BlockId(1),
        arguments: vec![ValueId(position)],
    };
    // Each branch passes its own validated slice to the common content projection.
    let entry = Block {
        parameters: params
            .iter()
            .enumerate()
            .map(|(i, &ty)| (ValueId(i), ty))
            .collect(),
        instructions: vec![],
        terminator: Terminator::Branch {
            condition: ValueId(flag),
            yes: edge(yes),
            no: edge(no),
        },
    };
    let exit = Block {
        parameters: vec![(ValueId(3), Type::Str)],
        instructions: vec![Instruction {
            result: ValueId(4),
            operation: Operation::StringFromStr(ValueId(3)),
        }],
        terminator: Terminator::Return(ValueId(4)),
    };
    Ok(Function {
        parameters: params,
        result: Type::String,
        blocks: vec![entry, exit],
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_ir::{FunctionId, Value as Runtime};

    #[test]
    #[ignore = "requires pinned borrowed choice extraction"]
    fn choices() {
        let input = std::fs::read(std::env::var_os("LLBC_STRING_CHOICE").unwrap()).unwrap();
        let roots = ["swap", "first", "repeat", "choose"];
        let exports = roots
            .iter()
            .enumerate()
            .map(|(i, n)| json!({"name":n,"function":i}))
            .collect::<Vec<_>>();
        let spec = serde_json::to_vec(
            &json!({"roots":roots,"exports":exports,"boundary":"checked_rust_scalars"}),
        )
        .unwrap();
        let unit = compile_string_arguments(&input, &spec).unwrap().unwrap();
        assert_eq!(unit.boundary(), Boundary::CheckedRustStrings);
        for (l, r) in [("", "🍂"), ("a", "\0"), ("é", "e\u{301}"), ("漢", "字")] {
            for test in [true, false] {
                let x = || Runtime::Str(l.into());
                let y = || Runtime::Str(r.into());
                let b = || Runtime::Bool(test);
                for (id, (args, expected)) in [
                    ([x(), b(), y()], if test { r } else { l }),
                    ([b(), x(), y()], if test { l } else { r }),
                    ([x(), y(), b()], l),
                    ([x(), y(), b()], if test { l } else { r }),
                ]
                .into_iter()
                .enumerate()
                {
                    let eval = |values: &[Runtime]| unit.execute(FunctionId(id), values, 16);
                    assert_eq!(eval(&args), Ok(Runtime::String(expected.into())));
                    for i in 0..3 {
                        let mut invalid = args.clone();
                        invalid[i] = Runtime::String(l.into());
                        assert!(eval(&invalid).is_err());
                    }
                }
            }
        }
    }
}
