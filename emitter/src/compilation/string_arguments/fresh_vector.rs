//! A direct empty return, a single move, or a sequence of conversions
//! from shared str formals. The same fresh receiver must flow through
//! every push to the return, without intermediate reads or aliases.
use super::*;
use crate::scalar_core::vectors;
use core_ir::VectorElement;

const SHAPE: &str = "expected a fresh returned text vector";
const LOAN: &str = "expected the original two-phase vector loan";
const CALL: &str = "expected standard Vec and text operations";
const CLEAN: &str = "expected exact text vector drop and unwind";

#[derive(Clone, Copy)]
pub(super) enum Layout {
    Empty,
    Move,
    Copies { arity: usize, count: usize },
}

// The pinned extraction emits four temporary locals and twelve statements
// per conversion/push. Derive sizes from actual arrays before indexing or
// allocating anything based on input metadata.
pub(super) fn layout(b: &Value, slots: usize, steps: usize) -> Option<Layout> {
    let arity = usize::try_from(b["locals"]["arg_count"].as_u64()?).ok()?;
    match (arity, slots, steps) {
        (0, 1, 3) => Some(Layout::Empty),
        (1, 6, 19) => Some(Layout::Move),
        _ if arity > 0 && arity < slots => {
            let span = (slots - arity).checked_sub(2)?;
            let count = span / 4;
            (count > 0 && span.is_multiple_of(4) && steps == 8 + arity + 12 * count)
                .then_some(Layout::Copies { arity, count })
        }
        _ => None,
    }
}

impl Layout {
    fn binders(self) -> Value {
        let mut result = nominals::binders(false);
        if let Self::Copies { arity, .. } = self {
            let mut binder = nominals::binders(true)["regions"][0].clone();
            result["regions"] = Value::Array(
                (0..arity)
                    .map(|i| {
                        binder["index"] = json!(i);
                        binder.clone()
                    })
                    .collect(),
            );
        }
        result
    }
}

/// Return the argument itself. Never feed this public alias to the
/// temporary/record transfer rule or to a vector operation.
pub(super) fn transfer(
    source: &l::Source,
    d: &l::Declaration,
    text: &Intrinsics,
) -> Result<Function> {
    const MOVE: &str = "expected one direct text vector move";
    let b = &d.body["Structured"];
    let [ret, arg] = b["locals"]["locals"].as_array().ok_or(MOVE)?.as_slice() else {
        return Err(MOVE.into());
    };
    let vector = &arg["ty"];
    let elem = &vector["Untagged"]["Adt"]["generics"]["types"][0];
    checked_string(source, text, elem)?;
    let vecs = vectors::Intrinsics::identify(source)?;
    let parsed: l::Untagged<l::Type> = serde_json::from_value(vector.clone()).map_err(|_| MOVE)?;
    if !vecs
        .element(parsed.get())?
        .is_some_and(|t| text.is_string(t.get()))
        || vector["Untagged"]["Adt"]["generics"]["types"] != json!([elem])
        || d.signature != nominals::signature(&[vector], vector)
        || serde_json::to_value(&d.generics).ok() != Some(nominals::binders(false))
        || d.body.as_object().is_none_or(|m| m.len() != 1)
        || b["bound_body_regions"] != 1
        || b["locals"]["arg_count"] != 1
        || ![ret, arg].iter().enumerate().all(|(i, s)| {
            s["index"] == i
                && s["mutable"] == (i == 0)
                && &s["ty"] == vector
                && s["borrowck_constraints"] == json!([])
                && s.get("drop_flag_for") == Some(&Value::Null)
        })
    {
        return Err(MOVE.into());
    }
    let mut ids = optional::Ids::default();
    let steps = ids.kinds(&b["body"])?;
    let [_, _, release, _, _] = steps.as_slice() else {
        return Err(MOVE.into());
    };
    let place = slot(1, arg);
    let drop = &release["Drop"];
    let fp = &drop["fn_ptr"];
    let target = fp["kind"]["Fun"].as_u64().ok_or(CLEAN)? as usize;
    nominals::function(source, target)?;
    let parsed = serde_json::from_value(place.clone()).map_err(|_| CLEAN)?;
    if **release
        != json!({"Drop":{"place":place,"kind":"Conditional","fn_ptr":fp,"on_unwind":drop["on_unwind"]}})
        || fp["generics"]["regions"] != json!([{"Body":0}])
        || !vecs.validate_drop_metadata(&parsed, fp, &drop["kind"])?
        || ids.kinds(&drop["on_unwind"])?.into_iter().ne([
            json!({"StorageDead":1}),
            json!("UnwindResume"),
        ]
        .iter())
    {
        return Err(CLEAN.into());
    }
    let expected = [
        json!({"StorageLive":0}),
        json!({"Assign":[slot(0,ret),{"Use":[{"Move":place},"Yes"]}]}),
        (*release).clone(),
        json!({"StorageDead":1}),
        json!("Return"),
    ];
    if steps.into_iter().ne(expected.iter()) {
        return Err(MOVE.into());
    }
    let ty = Type::Vector(VectorElement::String);
    Ok(Function {
        parameters: vec![ty],
        result: ty,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), ty)],
            instructions: vec![],
            terminator: Terminator::Return(ValueId(0)),
        }],
    })
}

pub(super) fn lower(
    source: &l::Source,
    d: &l::Declaration,
    text: &mut Intrinsics,
) -> Result<Function> {
    let b = &d.body["Structured"];
    let slots = b["locals"]["locals"].as_array().ok_or(SHAPE)?;

    let mut ids = optional::Ids::default();
    let steps = ids.kinds(&b["body"])?;
    let shape = layout(b, slots.len(), steps.len()).ok_or(SHAPE)?;
    let (arity, count, bound) = match shape {
        Layout::Empty => (0, 0, 0),
        Layout::Move => (1, 1, 11),
        Layout::Copies { arity, count } => (arity, count, 14 * count + arity + 6),
    };
    if b["bound_body_regions"] != bound
        || d.body.as_object().is_none_or(|m| m.len() != 1)
        || serde_json::to_value(&d.generics).ok() != Some(shape.binders())
    {
        return Err(SHAPE.into());
    }
    let vecs = vectors::Intrinsics::identify(source)?;
    let vector = &slots[0]["ty"];
    let string = &vector["Untagged"]["Adt"]["generics"]["types"][0];
    checked_string(source, text, string)?;
    let parsed: l::Untagged<l::Type> = serde_json::from_value(vector.clone()).map_err(|_| SHAPE)?;
    let ty = vecs.element(parsed.get())?.ok_or(SHAPE)?;
    if !text.is_string(ty.get())
        || vector["Untagged"]["Adt"]["generics"]["types"] != json!([string])
    {
        return Err(SHAPE.into());
    }

    let local = |i: usize| slot(i, &slots[i]);
    let live = |i: usize| json!({"StorageLive":i});
    let dead = |i: usize| json!({"StorageDead":i});
    let check_slot = |i: usize, ty: &Value, mutable: bool| -> Result<()> {
        let s = &slots[i];
        if s["index"] != i
            || &s["ty"] != ty
            || s["mutable"] != mutable
            || s["borrowck_constraints"] != json!([])
            || s.get("drop_flag_for") != Some(&Value::Null)
        {
            return Err(SHAPE.into());
        }
        Ok(())
    };
    check_slot(0, vector, true)?;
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

    if slots.len() == 1 {
        let [start, new, ret] = steps.as_slice() else {
            return Err(SHAPE.into());
        };
        if d.signature != nominals::signature(&[], vector)
            || **start != live(0)
            || **ret != "Return"
        {
            return Err(SHAPE.into());
        }
        if !vecs.matches_new_call(&call(new, json!([]), 0, json!([]))?)? {
            return Err(CALL.into());
        }
        if ids
            .kinds(&new["Call"]["on_unwind"])?
            .into_iter()
            .ne([&json!("UnwindResume")])
        {
            return Err(CLEAN.into());
        }
        return Ok(producer(vec![], &[]));
    }

    let receiver = arity + 1;
    check_slot(receiver, vector, true)?;
    let unit = &slots[receiver + 1]["ty"];
    nominals::unit(source, unit)?;
    let new = steps[2];
    if !vecs.matches_new_call(&call(new, json!([]), receiver, json!([]))?)? {
        return Err(CALL.into());
    }
    let mut expected = vec![
        live(0),
        live(receiver),
        new.clone(),
        json!({"Borrowck":{"FakeRead":local(receiver)}}),
    ];
    let copied = matches!(shape, Layout::Copies { .. });
    let view = if copied {
        let id = slots[1]["ty"]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"]
            .as_u64()
            .ok_or(LOAN)? as usize;
        text.standalone_text(source, id)?;
        json!({"Untagged":{"Adt":{"id":id,"generics":args(json!([])),"builtin":"Str"}}})
    } else {
        Value::Null
    };
    let reference = |region: Value| json!({"Untagged":{"Ref":[region,view,"Shared"]}});
    if copied {
        let mut params = Vec::new();
        for i in 0..arity {
            params.push(reference(json!({"Var":{"Free":i}})));
            check_slot(i + 1, &reference(json!({"Body":3*count+1+i})), false)?;
        }
        if d.signature != nominals::signature(&params.iter().collect::<Vec<_>>(), vector) {
            return Err(SHAPE.into());
        }
    } else {
        check_slot(1, string, false)?;
        if d.signature != nominals::signature(&[string], vector) {
            return Err(SHAPE.into());
        }
    }
    let meta = json!({"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":unit}}});
    let mut operands = Vec::new();
    // Charon assigns regions to the call-site substitutions and locals
    // before the inferred Copy, release and receiver regions. The first
    // push introduces the receiver's shared unwind destructor.
    let inferred_base = 5 * count + arity + 3;
    let mut unwinds = Vec::new();
    for i in 0..count {
        let dest = receiver + 1 + 4 * i;
        let loan = dest + 1;
        let item = dest + 2;
        let start = 4 + 12 * i;
        let borrow = steps[start + 2];
        let region = if copied {
            3 * count + arity + 2 + 2 * i
        } else {
            1
        };
        check_slot(dest, unit, false)?;
        check_slot(
            loan,
            &json!({"Untagged":{"Ref":[{"Body":region},vector,"Mut"]}}),
            true,
        )?;
        check_slot(item, string, true)?;
        if *borrow
            != json!({"Assign":[local(loan),{"Ref":{"place":local(receiver),"kind":"TwoPhaseMut","ptr_metadata":meta}}]})
        {
            return Err(LOAN.into());
        }
        expected.extend([live(dest), live(loan), borrow.clone(), live(item)]);
        let (push, push_region) = if copied {
            let temp = dest + 3;
            check_slot(temp, &reference(json!({"Body":region+1})), true)?;
            let copy = &steps[start + 5]["Assign"][1]["Use"][0]["Copy"];
            let arg = copy[0]["kind"]["Local"]
                .as_u64()
                .and_then(|id| usize::try_from(id).ok())
                .filter(|n| (1..=arity).contains(n))
                .ok_or(LOAN)?;
            let witness = &copy[1];
            let inferred = inferred_base + 9 * i + if i == 0 { 0 } else { 3 };
            if !shared_str_copy(source, witness, &view, bound as u64)
                || witness["Untagged"]["kind"]["TraitImpl"]["generics"]["regions"][0]
                    != json!({"Body":inferred+1})
                || witness["Untagged"]["trait_decl_ref"]["generics"]["types"][0]
                    != reference(json!({"Body":inferred}))
            {
                return Err(LOAN.into());
            }
            let convert = steps[start + 6];
            let from = call(
                convert,
                json!([{"Move":local(temp)}]),
                item,
                json!([{"Body":3*i+1}]),
            )?;
            if !text.validate_from_str_call(&from, true)? {
                return Err(CALL.into());
            }
            expected.extend([
                live(temp),
                json!({"Assign":[local(temp),{"Use":[{"Copy":[local(arg),witness]},"Yes"]}]}),
                convert.clone(),
                dead(temp),
            ]);
            operands.push(arg - 1);
            unwinds.push((
                &convert["Call"]["on_unwind"],
                vec![(receiver, inferred_base + 5)],
            ));
            (steps[start + 8], inferred_base + 9 * (i + 1))
        } else {
            expected.push(json!({"Assign":[local(item),{"Use":[{"Move":local(1)},"Yes"]}]}));
            operands.push(0);
            (steps[start + 5], 6)
        };
        let append = call(
            push,
            json!([{"Move":local(loan)},{"Move":local(item)}]),
            dest,
            json!([{"Body":push_region}]),
        )?;
        if !vecs.validate_push_call(&append)? {
            return Err(CALL.into());
        }
        expected.extend([push.clone(), dead(item), dead(loan), dead(dest)]);
        unwinds.push((
            &push["Call"]["on_unwind"],
            if copied {
                vec![(item, push_region + 1), (receiver, inferred_base + 5)]
            } else {
                vec![(item, 7), (receiver, 9), (1, 2)]
            },
        ));
    }
    let exit = steps[expected.len() + 1];
    expected.extend([
        json!({"Assign":[local(0),{"Use":[{"Move":local(receiver)},"Yes"]}]}),
        exit.clone(),
        dead(receiver),
    ]);
    let panic = l::generated_destruct::panic_in_cleanup(source)?.ok_or(CLEAN)?;
    let terminate =
        json!({"UnwindTerminate":["InCleanup",{"id":panic,"generics":args(json!([]))}]});
    let release_args = || (1..=arity).rev().map(dead);
    let resume = release_args()
        .chain([json!("UnwindResume")])
        .collect::<Vec<_>>();
    let terminate = release_args().chain([terminate]).collect::<Vec<_>>();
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
        if index != receiver {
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

    let mut unwind = |body: &Value, releases: &[(usize, usize)]| -> Result<()> {
        let cleanup = ids.kinds(body)?;
        if cleanup.len() != releases.len() + resume.len()
            || cleanup[releases.len()..].iter().copied().ne(resume.iter())
        {
            return Err(CLEAN.into());
        }
        for (release, &(index, region)) in cleanup.into_iter().zip(releases) {
            destructor(release, index, region)?;
            let tail = &release["Drop"]["on_unwind"];
            if ids.kinds(tail)?.into_iter().ne(terminate.iter()) {
                return Err(CLEAN.into());
            }
        }

        Ok(())
    };
    unwind(
        &new["Call"]["on_unwind"],
        if copied { &[] } else { &[(1, 2)] },
    )?;
    for (body, releases) in unwinds {
        unwind(body, &releases)?;
    }
    if copied {
        destructor(exit, receiver, bound - 1)?;
        unwind(&exit["Drop"]["on_unwind"], &[])?;
    } else {
        destructor(exit, 2, 8)?;
        unwind(&exit["Drop"]["on_unwind"], &[(1, 2)])?;
        let release = steps[16];
        destructor(release, 1, 10)?;
        unwind(&release["Drop"]["on_unwind"], &[])?;
        expected.push(release.clone());
    }
    expected.extend(release_args());
    expected.push(json!("Return"));
    if steps.into_iter().ne(expected.iter()) {
        return Err(SHAPE.into());
    }
    let ty = if copied { Type::Str } else { Type::String };
    Ok(producer(vec![ty; arity], &operands))
}

pub(in crate::compilation) fn producer(parameters: Vec<Type>, operands: &[usize]) -> Function {
    let v = ValueId;
    let n = parameters.len();
    let mut receiver = v(n);
    let mut instructions = vec![Instruction {
        result: receiver,
        operation: Operation::VectorEmpty(VectorElement::String),
    }];
    for &arg in operands {
        let mut value = v(arg);
        if parameters[arg] == Type::Str {
            let result = v(n + instructions.len());
            instructions.push(Instruction {
                result,
                operation: Operation::StringFromStr(value),
            });
            value = result;
        }
        let result = v(n + instructions.len());
        instructions.push(Instruction {
            result,
            operation: Operation::VectorAppend {
                vector: receiver,
                value,
            },
        });
        receiver = result;
    }
    let formals = parameters
        .iter()
        .enumerate()
        .map(|(i, ty)| (v(i), *ty))
        .collect();
    Function {
        parameters,
        result: Type::Vector(VectorElement::String),
        blocks: vec![Block {
            parameters: formals,
            instructions,
            terminator: Terminator::Return(receiver),
        }],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_ir::{FunctionId, Value as C};

    #[test]
    #[ignore = "requires LLBC_TEXT_VECTOR_MOVE extracted on the selected target"]
    fn identity() {
        let source = std::fs::read(std::env::var_os("LLBC_TEXT_VECTOR_MOVE").unwrap()).unwrap();
        let spec=br#"{"roots":["send"],"exports":[{"name":"send","function":0}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile_string_arguments(&source, spec).unwrap().unwrap();
        assert_eq!(unit.boundary(), Boundary::CheckedRustStrings);
        assert!(unit.host_capabilities().is_empty());
        assert!(unit.functions()[0].ir().blocks[0].instructions.is_empty());
        for words in [vec![], vec![""], vec!["a\0b", "💚", "e\u{301}"]] {
            let input = C::vector(
                VectorElement::String,
                words.into_iter().map(|s| C::String(s.into())).collect(),
            );
            assert_eq!(
                unit.execute(FunctionId(0), std::slice::from_ref(&input), 4)
                    .unwrap(),
                input
            );
        }
        let wrong = C::vector(VectorElement::Bool, vec![]);
        assert!(unit.execute(FunctionId(0), &[wrong], 4).is_err());
    }
    #[test]
    #[ignore = "requires LLBC_TEXT_SEQUENCE extracted on the selected target"]
    fn ordered_copies() {
        let source = std::fs::read(std::env::var_os("LLBC_TEXT_SEQUENCE").unwrap()).unwrap();
        let spec=br#"{"roots":["pair","repeat","reordered"],"exports":[{"name":"pair","function":0},{"name":"repeat","function":1},{"name":"reordered","function":2}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile_string_arguments(&source, spec).unwrap().unwrap();
        assert_eq!(unit.boundary(), Boundary::CheckedRustStrings);
        assert!(unit.host_capabilities().is_empty());
        for words in [["", "a", "b"], ["🌳", "\0", "é"], ["a", "a", "a"]] {
            for (id, arity, expected) in [
                (0, 2, &[0, 1][..]),
                (1, 1, &[0, 0][..]),
                (2, 3, &[1, 0, 2, 1][..]),
            ] {
                let args = words[..arity]
                    .iter()
                    .map(|s| C::Str((*s).into()))
                    .collect::<Vec<_>>();
                let value = expected
                    .iter()
                    .map(|&index: &usize| C::String(words[index].into()))
                    .collect::<Vec<_>>();
                assert_eq!(
                    unit.execute(FunctionId(id), &args, 32).unwrap(),
                    C::vector(VectorElement::String, value)
                );
                let mut wrong = args;
                wrong[0] = C::String(words[0].into());
                assert!(unit.execute(FunctionId(id), &wrong, 32).is_err());
            }
        }
    }

    #[test]
    #[ignore = "requires LLBC_OWNED_TEXT_VECTOR extracted on the selected target"]
    fn direct_producers() {
        let source = std::fs::read(std::env::var_os("LLBC_OWNED_TEXT_VECTOR").unwrap()).unwrap();
        let spec=br#"{"roots":["empty_words","move_word"],"exports":[{"name":"empty_words","function":0},{"name":"move_word","function":1}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile_string_arguments(&source, spec).unwrap().unwrap();
        assert_eq!(unit.boundary(), Boundary::CheckedRustStrings);
        assert!(unit.host_capabilities().is_empty());
        assert_eq!(
            unit.execute(FunctionId(0), &[], 16).unwrap(),
            C::vector(VectorElement::String, vec![])
        );
        for value in ["", "hi", "a\0b", "🌳"] {
            let input = C::String(value.into());
            assert_eq!(
                unit.execute(FunctionId(1), std::slice::from_ref(&input), 16)
                    .unwrap(),
                C::vector(VectorElement::String, vec![input])
            );
            assert!(
                unit.execute(FunctionId(1), &[C::Str(value.into())], 16)
                    .is_err()
            );
        }
    }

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
