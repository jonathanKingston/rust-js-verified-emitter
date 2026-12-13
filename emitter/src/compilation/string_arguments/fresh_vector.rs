//! A fresh vector returned after its only push. Nothing can observe the
//! reserved receiver before the conversion, and no place aliases the result.
use super::*;
use crate::scalar_core::vectors;
use core_ir::VectorElement;

const SHAPE: &str = "expected a fresh returned text vector";
const LOAN: &str = "expected the original two-phase vector loan";
const CALL: &str = "expected standard Vec and text operations";
const CLEAN: &str = "expected exact text vector drop and unwind";

pub(super) fn lower(
    source: &l::Source,
    d: &l::Declaration,
    text: &mut Intrinsics,
) -> Result<Function> {
    let b = &d.body["Structured"];
    let slots = b["locals"]["locals"].as_array().ok_or(SHAPE)?;
    if slots.len() != 7
        || b["locals"]["arg_count"] != 1
        || b["bound_body_regions"] != 21
        || d.body.as_object().is_none_or(|m| m.len() != 1)
        || serde_json::to_value(&d.generics).ok() != Some(nominals::binders(true))
    {
        return Err(SHAPE.into());
    }
    let vecs = vectors::Intrinsics::identify(source)?;
    let vector = &slots[0]["ty"];
    let unit = &slots[3]["ty"];
    let string = &slots[5]["ty"];
    checked_string(source, text, string)?;
    nominals::unit(source, unit)?;
    let parsed: l::Untagged<l::Type> = serde_json::from_value(vector.clone()).map_err(|_| SHAPE)?;
    let ty = vecs.element(parsed.get())?.ok_or(SHAPE)?;
    if !text.is_string(ty.get())
        || vector["Untagged"]["Adt"]["generics"]["types"] != json!([string])
    {
        return Err(SHAPE.into());
    }
    let id = slots[1]["ty"]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"]
        .as_u64()
        .ok_or(LOAN)? as usize;
    text.standalone_text(source, id)?;
    let view = json!({"Untagged":{"Adt":{"id":id,"generics":args(json!([])),"builtin":"Str"}}});
    let reference = |region: Value| json!({"Untagged":{"Ref":[region,view,"Shared"]}});
    let loan = json!({"Untagged":{"Ref":[{"Body":6},vector,"Mut"]}});
    let types = [
        vector,
        &reference(json!({"Body":4})),
        vector,
        unit,
        &loan,
        string,
        &reference(json!({"Body":7})),
    ];
    if d.signature != nominals::signature(&[&reference(json!({"Var":{"Free":0}}))], vector)
        || !slots.iter().enumerate().all(|(i, s)| {
            s["index"] == i
                && &s["ty"] == types[i]
                && s["mutable"] == !matches!(i, 1 | 3)
                && s["borrowck_constraints"] == json!([])
                && s.get("drop_flag_for") == Some(&Value::Null)
        })
    {
        return Err(SHAPE.into());
    }
    let mut ids = optional::Ids::default();
    let steps = ids.kinds(&b["body"])?;
    let [
        _,
        _,
        new,
        _,
        _,
        _,
        borrow,
        _,
        _,
        copy,
        convert,
        _,
        push,
        _,
        _,
        _,
        _,
        exit,
        _,
        _,
        _,
    ] = steps.as_slice()
    else {
        return Err(SHAPE.into());
    };
    let local = |i: usize| slot(i, &slots[i]);
    let live = |i: usize| json!({"StorageLive":i});
    let dead = |i: usize| json!({"StorageDead":i});
    let meta = json!({"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":unit}}});
    if **borrow
        != json!({"Assign":[local(4),{"Ref":{"place":local(2),"kind":"TwoPhaseMut","ptr_metadata":meta}}]})
    {
        return Err(LOAN.into());
    }
    let witness = &copy["Assign"][1]["Use"][0]["Copy"][1];
    if !shared_str_copy(source, witness, &view, 21)
        || witness["Untagged"]["kind"]["TraitImpl"]["generics"]["regions"][0] != json!({"Body":10})
        || witness["Untagged"]["trait_decl_ref"]["generics"]["types"][0]
            != reference(json!({"Body":9}))
    {
        return Err(LOAN.into());
    }

    // Check the resolved declaration, instantiation and every argument
    // place. The caller, rather than the intrinsic, owns unwind validation.
    let call = |step: &Value,
                params: Value,
                dest: usize,
                region: Value|
     -> Result<l::CallStatement> {
        let stmt = &step["Call"];
        let target = &stmt["call"]["func"]["Regular"];
        let id = target["kind"]["Fun"].as_u64().ok_or(CALL)? as usize;
        nominals::function(source, id)?;
        let generics = &target["generics"];
        if generics["regions"] != region
            || *step
                != json!({"Call":{"call":{"func":{"Regular":{"kind":{"Fun":id},"generics":generics}},
                "args":params,"safety":"Inherit"},"dest":local(dest),"on_unwind":stmt["on_unwind"]}})
        {
            return Err(CALL.into());
        }
        serde_json::from_value(stmt.clone()).map_err(|_| CALL.into())
    };
    let create = call(new, json!([]), 2, json!([]))?;
    let from = call(convert, json!([{"Move":local(6)}]), 5, json!([{"Body":1}]))?;
    let append = call(
        push,
        json!([{"Move":local(4)},{"Move":local(5)}]),
        3,
        json!([{"Body":18}]),
    )?;
    if !vecs.matches_new_call(&create)?
        || !text.validate_from_str_call(&from, true)?
        || !vecs.validate_push_call(&append)?
    {
        return Err(CALL.into());
    }
    let panic = l::generated_destruct::panic_in_cleanup(source)?.ok_or(CLEAN)?;
    let terminate =
        json!({"UnwindTerminate":["InCleanup",{"id":panic,"generics":args(json!([]))}]});
    let resume = [dead(1), json!("UnwindResume")];
    let glue = text.standard_destructor(source)?;
    let destructor = |step: &Value, index: usize, region: usize| -> Result<()> {
        let drop = &step["Drop"];
        let fp = &drop["fn_ptr"];
        let target = fp["kind"]["Fun"].as_u64().ok_or(CLEAN)? as usize;
        nominals::function(source, target)?;
        let regions = json!([{"Body":region}]);
        if *step
            != json!({"Drop":{"place":local(index),"kind":"Conditional","fn_ptr":fp,"on_unwind":drop["on_unwind"]}})
            || fp["generics"]["regions"] != regions
        {
            return Err(CLEAN.into());
        }
        if index == 5 {
            if *fp != json!({"kind":{"Fun":glue},"generics":args(regions)}) {
                return Err(CLEAN.into());
            }
        } else {
            let place = serde_json::from_value(local(index)).map_err(|_| CLEAN)?;
            if !vecs.validate_drop_metadata(&place, fp, &drop["kind"])? {
                return Err(CLEAN.into());
            }
        }
        Ok(())
    };
    for (step, releases) in [
        (*new, &[][..]),
        (*convert, &[(2, 14)][..]),
        (*push, &[(5, 19), (2, 14)][..]),
    ] {
        let cleanup = ids.kinds(&step["Call"]["on_unwind"])?;
        if cleanup.len() != releases.len() + 2
            || cleanup[releases.len()..].iter().copied().ne(resume.iter())
        {
            return Err(CLEAN.into());
        }
        for (release, &(index, region)) in cleanup.into_iter().zip(releases) {
            destructor(release, index, region)?;
            let tail = &release["Drop"]["on_unwind"];
            if ids
                .kinds(tail)?
                .into_iter()
                .ne([dead(1), terminate.clone()].iter())
            {
                return Err(CLEAN.into());
            }
        }
    }
    destructor(exit, 2, 20)?;
    if ids
        .kinds(&exit["Drop"]["on_unwind"])?
        .into_iter()
        .ne(resume.iter())
    {
        return Err(CLEAN.into());
    }
    let expected = [
        live(0),
        live(2),
        (*new).clone(),
        json!({"Borrowck":{"FakeRead":local(2)}}),
        live(3),
        live(4),
        (*borrow).clone(),
        live(5),
        live(6),
        json!({"Assign":[local(6),{"Use":[{"Copy":[local(1),witness]},"Yes"]}]}),
        (*convert).clone(),
        dead(6),
        (*push).clone(),
        dead(5),
        dead(4),
        dead(3),
        json!({"Assign":[local(0),{"Use":[{"Move":local(2)},"Yes"]}]}),
        (*exit).clone(),
        dead(2),
        dead(1),
        json!("Return"),
    ];
    if steps.into_iter().ne(expected.iter()) {
        return Err(SHAPE.into());
    }
    let v = ValueId;
    Ok(Function {
        parameters: vec![Type::Str],
        result: Type::Vector(VectorElement::String),
        blocks: vec![Block {
            parameters: vec![(v(0), Type::Str)],
            instructions: vec![
                Instruction {
                    result: v(1),
                    operation: Operation::VectorEmpty(VectorElement::String),
                },
                Instruction {
                    result: v(2),
                    operation: Operation::StringFromStr(v(0)),
                },
                Instruction {
                    result: v(3),
                    operation: Operation::VectorAppend {
                        vector: v(1),
                        value: v(2),
                    },
                },
            ],
            terminator: Terminator::Return(v(3)),
        }],
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_ir::{FunctionId, Value as C};

    #[test]
    #[ignore = "requires LLBC_FRESH_TEXT_VECTOR extracted on the selected target"]
    fn owned_singleton() {
        let source = std::fs::read(std::env::var_os("LLBC_FRESH_TEXT_VECTOR").unwrap()).unwrap();
        let spec=br#"{"roots":["collect_word"],"exports":[{"name":"collect_word","function":0}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile_string_arguments(&source, spec).unwrap().unwrap();
        assert_eq!(unit.boundary(), Boundary::CheckedRustStrings);
        assert!(unit.host_capabilities().is_empty());
        let root = FunctionId(0);
        for input in ["", "é", "a\0b", "🎯"] {
            assert_eq!(
                unit.execute(root, &[C::Str(input.into())], 16).unwrap(),
                C::vector(VectorElement::String, vec![C::String(input.into())])
            );
            assert!(unit.execute(root, &[C::String(input.into())], 16).is_err());
        }
        let mut changed = unit.functions()[0].ir().clone();
        let block = &mut changed.blocks[0];
        block.instructions[2].operation = Operation::VectorAppend {
            vector: ValueId(2),
            value: ValueId(1),
        };
        assert!(changed.validate(unit.profile()).is_err());
    }
}
