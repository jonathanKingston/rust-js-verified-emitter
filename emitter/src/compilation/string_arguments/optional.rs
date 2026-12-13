//! Conditional transfer of an owned String into a fresh standard Option or Result.
//! Both branches join before the formal's conditional release. A moved
//! String is never copied or dropped through a second source place.
use super::*;
use crate::scalar_core::readonly_host_leaf::copy_bool;
use core_ir::{BlockId, Edge, OptionPayload};

const SHAPE: &str = "expected a conditional owned String transfer";
const RELEASE: &str = "invalid conditional String cleanup";

// Check all blocks, including the unwind-only double-drop edge, with
// distinct Charon identities. Spans and local debug names are immaterial.
#[derive(Default)]
pub(super) struct Ids {
    steps: BTreeSet<u64>,
    blocks: BTreeSet<u64>,
}
impl Ids {
    pub(super) fn kinds<'a>(&mut self, block: &'a Value) -> Result<Vec<&'a Value>> {
        if !block["id"].as_u64().is_some_and(|i| self.blocks.insert(i)) {
            return Err(SHAPE.into());
        }
        block["statements"]
            .as_array()
            .ok_or(SHAPE)?
            .iter()
            .map(|s| {
                if !s["id"].as_u64().is_some_and(|i| self.steps.insert(i)) {
                    return Err(SHAPE.into());
                }
                Ok(&s["kind"])
            })
            .collect()
    }
}

pub(super) fn lower(
    source: &l::Source,
    d: &l::Declaration,
    text: &mut Intrinsics,
    layout: TextOutput,
) -> Result<Function> {
    let b = &d.body["Structured"];
    let slots = b["locals"]["locals"].as_array().ok_or(SHAPE)?;
    if d.body.as_object().is_none_or(|o| o.len() != 1)
        || b["locals"]["arg_count"] != 2
        || b["bound_body_regions"] != 3
        || slots.len() != 5
        || !slots.iter().enumerate().all(|(i, s)| {
            s["index"] == i
                && s["mutable"] == (i == 0 || i >= 3)
                && s["borrowck_constraints"] == json!([])
                && s.get("drop_flag_for") == Some(&Value::Null)
        })
    {
        return Err(SHAPE.into());
    }
    let boolean = json!({"Untagged":{"Scalar":"Bool"}});
    let flag = if slots[1]["ty"] == boolean { 1usize } else { 2 };
    let owner = 3 - flag;
    let string = &slots[owner]["ty"];
    checked_string(source, text, string)?;
    let word = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
    let adt = layout.adt(string, &word);
    let success = layout.success();
    let out = json!({"Untagged":{"Adt":adt}});
    if slots[flag]["ty"] != boolean
        || slots[3]["ty"] != boolean
        || slots[4]["ty"] != *string
        || slots[0]["ty"] != out
        || serde_json::to_value(&d.generics).ok() != Some(nominals::binders(false))
        || d.signature != nominals::signature(&[&slots[1]["ty"], &slots[2]["ty"]], &out)
    {
        return Err(SHAPE.into());
    }

    let mut ids = Ids::default();
    let body = ids.kinds(&b["body"])?;
    let [live, temp, copy, branch, kill, release, second, first, ret] = body.as_slice() else {
        return Err(SHAPE.into());
    };
    let local = |i: usize| slot(i, &slots[i]);
    let arms = &branch["Switch"]["branches"];
    let Some([yes, no]) = arms.as_array().map(Vec::as_slice) else {
        return Err(SHAPE.into());
    };
    if **live != json!({"StorageLive":0})
        || **temp != json!({"StorageLive":3})
        || **copy
            != json!({"Assign":[local(3),{"Use":[{"Copy":[local(flag),copy_bool(source)?]},"Yes"]}]})
        || **branch
            != json!({"Switch":{"data":{
            "scrutinee":{"Value":{"Move":local(3)}},
            "branches":[[{"Untagged":{"kind":{"Bool":false},"ty":boolean}},1]],"fallback":0
        },"branches":arms}})
        || **kill != json!({"StorageDead":3})
        || **second != json!({"StorageDead":2})
        || **first != json!({"StorageDead":1})
        || **ret != "Return"
    {
        return Err(SHAPE.into());
    }
    let glue = text.standard_destructor(source)?;
    let panic = l::generated_destruct::panic_in_cleanup(source)?.ok_or(RELEASE)?;
    let drop = |place, region, cleanup: &Value| {
        json!({"Drop":{"place":local(place),"kind":"Conditional",
        "fn_ptr":{"kind":{"Fun":glue},"generics":args(json!([{"Body":region}]))},"on_unwind":cleanup}})
    };
    let some = ids.kinds(yes)?;
    let none = ids.kinds(no)?;
    let (moved, empty, when_true) = if some.len() == 5 {
        (some, none, true)
    } else {
        (none, some, false)
    };
    let [create, take, wrap, dispose, dead] = moved.as_slice() else {
        return Err(SHAPE.into());
    };
    let [absent] = empty.as_slice() else {
        return Err(SHAPE.into());
    };
    if **create != json!({"StorageLive":4})
        || **take != json!({"Assign":[local(4),{"Use":[{"Move":local(owner)},"Yes"]}]})
        || **wrap
            != json!({"Assign":[local(0),{"Aggregate":[{"Adt":[adt,success,null]},[{"Move":local(4)}]]}]})
        || **dead != json!({"StorageDead":4})
    {
        return Err(SHAPE.into());
    }
    let error = match layout {
        TextOutput::Optional(_) => {
            if **absent != json!({"Assign":[local(0),{"Aggregate":[{"Adt":[adt,0,null]},[]]}]}) {
                return Err(SHAPE.into());
            }
            None
        }
        TextOutput::Result(_) => {
            let (n, literal) = results::error_literal(absent, &word)?;
            if **absent
                != json!({"Assign":[local(0),{"Aggregate":[{"Adt":[adt,1,null]},[literal]]}]})
            {
                return Err(SHAPE.into());
            }
            Some(n)
        }
    };
    let cleanup = &dispose["Drop"]["on_unwind"];
    let on_error = ids.kinds(cleanup)?;
    let [remaining, _, _, _] = on_error.as_slice() else {
        return Err(RELEASE.into());
    };
    let double = &remaining["Drop"]["on_unwind"];
    let closing = &release["Drop"]["on_unwind"];
    let resume = json!("UnwindResume");
    let terminate =
        json!({"UnwindTerminate":["InCleanup",{"id":panic,"generics":args(json!([]))}]});
    // The join drop gets the later region when the taken edge comes first.
    let (inner, outer) = if when_true { (1, 2) } else { (2, 1) };
    if **dispose != drop(4, 0, cleanup)
        || **remaining != drop(owner, inner, double)
        || **release != drop(owner, outer, closing)
        || on_error[1..] != [*second, *first, &resume]
        || ids.kinds(double)? != [*second, *first, &terminate]
        || ids.kinds(closing)? != [*second, *first, &resume]
    {
        return Err(RELEASE.into());
    }
    if let Some(n) = error {
        return Ok(results::producer(
            owner - 1,
            flag - 1,
            when_true,
            results::ErrorInput::Literal(n),
            Type::String,
        ));
    }
    Ok(producer(owner - 1, flag - 1, when_true, Type::String))
}

pub(super) fn producer(owner: usize, flag: usize, when_true: bool, ty: Type) -> Function {
    let mut parameters = vec![Type::Bool; 2];
    parameters[owner] = ty;
    let yes = Edge {
        target: BlockId(1),
        arguments: vec![ValueId(owner)],
    };
    let no = Edge {
        target: BlockId(2),
        arguments: vec![],
    };
    let (yes, no) = if when_true { (yes, no) } else { (no, yes) };
    let head = Block {
        parameters: parameters
            .iter()
            .enumerate()
            .map(|(i, t)| (ValueId(i), *t))
            .collect(),
        instructions: vec![],
        terminator: Terminator::Branch {
            condition: ValueId(flag),
            yes,
            no,
        },
    };
    let arm = |parameters, id, operation| Block {
        parameters,
        instructions: vec![Instruction {
            result: ValueId(id),
            operation,
        }],
        terminator: Terminator::Return(ValueId(id)),
    };
    let success = if ty == Type::Str {
        Block {
            parameters: vec![(ValueId(2), ty)],
            instructions: vec![
                Instruction {
                    result: ValueId(5),
                    operation: Operation::StringFromStr(ValueId(2)),
                },
                Instruction {
                    result: ValueId(3),
                    operation: Operation::OptionSome(ValueId(5)),
                },
            ],
            terminator: Terminator::Return(ValueId(3)),
        }
    } else {
        arm(vec![(ValueId(2), ty)], 3, Operation::OptionSome(ValueId(2)))
    };
    Function {
        parameters,
        result: Type::Option(OptionPayload::String),
        blocks: vec![
            head,
            success,
            arm(vec![], 4, Operation::OptionNone(OptionPayload::String)),
        ],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_ir::{FunctionId, Value as CoreValue};

    #[test]
    #[ignore = "requires the pinned conditional text fixture"]
    fn both_orders() {
        let source = std::fs::read(std::env::var_os("LLBC_OPTIONAL_TEXT").unwrap()).unwrap();
        let spec=br#"{"roots":["present","reversed"],"exports":[{"name":"present","function":0},{"name":"reversed","function":1}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile_string_arguments(&source, spec).unwrap().unwrap();
        assert_eq!(unit.boundary(), Boundary::CheckedRustStrings);
        assert!(unit.host_capabilities().is_empty());
        for (i, params) in [[Type::String, Type::Bool], [Type::Bool, Type::String]]
            .into_iter()
            .enumerate()
        {
            let f = unit.functions()[i].ir();
            assert_eq!(f.parameters, params);
            assert_eq!(f.result, Type::Option(OptionPayload::String));
            for text in ["", "a\0b", "é", "🎯"] {
                for keep in [false, true] {
                    let owned = CoreValue::String(text.into());
                    let mut args = [owned.clone(), CoreValue::Bool(keep)];
                    if i == 1 {
                        args.reverse();
                    }
                    let result = unit.execute(FunctionId(i), &args, 32).unwrap();
                    assert_eq!(
                        result,
                        CoreValue::Option {
                            payload: OptionPayload::String,
                            value: (keep == (i == 0)).then(|| owned.into())
                        }
                    );
                    args.reverse();
                    assert!(unit.execute(FunctionId(i), &args, 32).is_err());
                }
            }
        }
    }
}
