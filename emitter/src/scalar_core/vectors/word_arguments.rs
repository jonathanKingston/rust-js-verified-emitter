//! Source authority for one live Vec<u32> receiver. Reuse the ordinary
//! Index, push, Copy and drop witnesses before assigning a Core role.
use super::{Intrinsics, Result, external_remove::canonical_unit, l, vector};
use crate::scalar_core::{dispatch_prefix::nominals, readonly_host_leaf};
use core_ir::word_vectors::Action;
use serde_json::{Value, json};

const ROOT: &str = "expected a closed word vector receiver";
const FLOW: &str = "word vector move, borrow or result mismatch";
const CLEANUP: &str = "word vector release or unwind mismatch";
const CALL: &str = "word vector call or instantiation mismatch";

fn word() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}
fn size() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}})
}
fn loan(ty: &Value, region: Value, mode: &str) -> Value {
    json!({"Untagged":{"Ref":[region,ty,mode]}})
}
fn kinds(block: &Value) -> Result<Vec<&Value>> {
    block["statements"]
        .as_array()
        .ok_or(FLOW)?
        .iter()
        .map(|s| s.get("kind").ok_or_else(|| FLOW.into()))
        .collect()
}
fn live(i: usize) -> Value {
    json!({"StorageLive":i})
}
fn dead(i: usize) -> Value {
    json!({"StorageDead":i})
}
fn slot(i: usize, ty: &Value) -> Value {
    json!({"kind":{"Local":i},"ty":ty})
}
fn borrowed(dest: Value, place: Value, kind: &str, unit: &Value) -> Value {
    json!({"Assign":[dest,{"Ref":{"place":place,"kind":kind,"ptr_metadata":{"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":unit}}}}}]})
}
fn copied(dest: Value, place: Value, witness: &Value) -> Value {
    json!({"Assign":[dest,{"Use":[{"Copy":[place,witness]},"Yes"]}]})
}

struct Frame<'a> {
    intrinsics: &'a Intrinsics,
    vector: Value,
    unit: Value,
    copy: Value,
    args: usize,
}
impl Frame<'_> {
    fn check_exit(&self, block: &Value, unwind: bool) -> Result<()> {
        let mut expected = (1..=self.args).rev().map(dead).collect::<Vec<_>>();
        expected.push(if unwind {
            let panic=self.intrinsics.panic_in_cleanup.ok_or(CLEANUP)?;
            json!({"UnwindTerminate":["InCleanup",{"id":panic,"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}}]})
        }else{json!("UnwindResume")});
        if kinds(block)?.into_iter().ne(expected.iter()) {
            return Err(CLEANUP.into());
        }
        Ok(())
    }
    fn release(&self, step: &Value, region: usize, unwind: bool) -> Result<()> {
        let drop = &step["Drop"];
        let ptr = &drop["fn_ptr"];
        let place = slot(1, &self.vector);
        if *step
            != json!({"Drop":{"place":place,"fn_ptr":ptr,"kind":"Conditional","on_unwind":drop["on_unwind"]}})
            || ptr["generics"]["regions"] != json!([{"Body":region}])
            || !self.intrinsics.validate_drop_metadata(
                &serde_json::from_value(place).map_err(|_| CLEANUP)?,
                ptr,
                &drop["kind"],
            )?
        {
            return Err(CLEANUP.into());
        }
        self.check_exit(&drop["on_unwind"], unwind)
    }
    fn on_failure(&self, call: &Value, region: Option<usize>) -> Result<()> {
        let cleanup = &call["on_unwind"];
        if let Some(region) = region {
            let steps = kinds(cleanup)?;
            let (first, tail) = steps.split_first().ok_or(CLEANUP)?;
            self.release(first, region, true)?;
            let mut expected = (1..=self.args).rev().map(dead).collect::<Vec<_>>();
            expected.push(json!("UnwindResume"));
            if tail.iter().copied().ne(expected.iter()) {
                return Err(CLEANUP.into());
            }
            Ok(())
        } else {
            self.check_exit(cleanup, false)
        }
    }
    fn read(&self, s: &[&Value], by_ref: bool) -> Result<Action> {
        let dynamic = self.args == 2;
        let first = self.args + 1;
        let item = slot(
            first,
            &loan(&word(), json!({"Body":if by_ref {3}else{1}}), "Shared"),
        );
        let receiver = slot(
            first + 1,
            &loan(&self.vector, json!({"Body":if by_ref {4}else{3}}), "Shared"),
        );
        let place = if by_ref {
            let arg = slot(1, &loan(&self.vector, json!({"Body":1}), "Shared"));
            json!({"kind":{"Projection":[arg,"Deref"]},"ty":self.vector})
        } else {
            slot(1, &self.vector)
        };
        let mut expected = vec![
            live(0),
            live(first),
            live(first + 1),
            borrowed(receiver.clone(), place, "Shared", &self.unit),
        ];
        if dynamic {
            // A single checked Copy of argument 2, followed by a widening
            // cast. Neither a different scalar nor a second read can enter.
            expected.extend([live(5),live(6),copied(slot(6,&word()),slot(2,&word()),&self.copy),
                json!({"Assign":[slot(5,&size()),{"UnaryOp":[{"Cast":size()["Untagged"]},{"Move":slot(6,&word())}]}]}),
                dead(6)]);
        }
        let invoke = *s.get(expected.len()).ok_or(FLOW)?;
        expected.push(invoke.clone());
        let source = json!({"kind":{"Projection":[item,"Deref"]},"ty":word()});
        expected.push(copied(slot(0, &word()), source, &self.copy));
        if dynamic {
            expected.push(dead(5));
        }
        expected.extend([dead(first + 1), dead(first)]);
        if !by_ref {
            let drop = *s.get(expected.len()).ok_or(FLOW)?;
            self.release(drop, 9, false)?;
            expected.push(drop.clone());
        }
        expected.extend((1..=self.args).rev().map(dead));
        expected.push(json!("Return"));
        if s.iter().copied().ne(expected.iter()) {
            return Err(FLOW.into());
        }

        let call = &invoke["Call"];
        let f = &call["call"]["func"]["Regular"];
        let id = f["kind"]["Fun"]
            .as_u64()
            .and_then(|id| usize::try_from(id).ok())
            .ok_or(CALL)?;
        let func = self
            .intrinsics
            .word_index(id, &word(), if by_ref { 8 } else { 7 })?;
        let (index, action) = if dynamic {
            (json!({"Move":slot(5,&size())}), Action::ReadArgument)
        } else {
            let literal =
                &call["call"]["args"][1]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1];
            let n = literal
                .as_str()
                .and_then(|s| s.parse::<u32>().ok())
                .filter(|n| *n < u32::MAX)
                .ok_or(CALL)?;
            (
                json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["Usize",n.to_string()]}},"ty":size()}}}),
                Action::Read(n),
            )
        };
        if *invoke
            != json!({"Call":{"call":{"func":func,"args":[{"Move":receiver},index],"safety":"Inherit"},"dest":item,"on_unwind":call["on_unwind"]}})
        {
            return Err(CALL.into());
        }
        self.on_failure(call, (!by_ref).then_some(8))?;
        Ok(action)
    }
    fn push(&self, s: &[&Value], by_ref: bool) -> Result<Action> {
        let (temp, method_region) = if by_ref { (3, 6) } else { (4, 5) };
        let place = if by_ref {
            let arg = slot(1, &loan(&self.vector, json!({"Body":1}), "Mut"));
            json!({"kind":{"Projection":[arg,"Deref"]},"ty":self.vector})
        } else {
            slot(1, &self.vector)
        };
        let receiver = slot(
            temp,
            &loan(&self.vector, json!({"Body":if by_ref{2}else{1}}), "Mut"),
        );
        let arg = slot(temp + 1, &word());
        let borrow = borrowed(receiver.clone(), place, "TwoPhaseMut", &self.unit);
        let copy = copied(arg.clone(), slot(2, &word()), &self.copy);
        let invoke = *s.get(if by_ref { 5 } else { 6 }).ok_or(FLOW)?;
        if by_ref {
            if s != [
                &live(0),
                &live(3),
                &borrow,
                &live(4),
                &copy,
                invoke,
                &dead(4),
                &dead(3),
                &dead(2),
                &dead(1),
                &json!("Return"),
            ] {
                return Err(FLOW.into());
            }
        } else {
            let transfer = json!({"Assign":[slot(0,&self.vector),{"Use":[{"Move":slot(1,&self.vector)},"Yes"]}]});
            let drop = *s.get(11).ok_or(FLOW)?;
            if s != [
                &live(0),
                &live(3),
                &live(4),
                &borrow,
                &live(5),
                &copy,
                invoke,
                &dead(5),
                &dead(4),
                &dead(3),
                &transfer,
                drop,
                &dead(2),
                &dead(1),
                &json!("Return"),
            ] {
                return Err(FLOW.into());
            }
            self.release(drop, 7, false)?;
        }
        let call = &invoke["Call"];
        let func = &call["call"]["func"];
        let dest = slot(if by_ref { 0 } else { 3 }, &self.unit);
        if *invoke
            != json!({"Call":{"call":{"func":func,"args":[{"Move":receiver},{"Move":arg}],"safety":"Inherit"},"dest":dest,"on_unwind":call["on_unwind"]}})
            || func["Regular"]["generics"]["regions"] != json!([{"Body":method_region}])
            || !self
                .intrinsics
                .validate_push_call(&serde_json::from_value(call.clone()).map_err(|_| CALL)?)?
        {
            return Err(CALL.into());
        }
        self.on_failure(call, (!by_ref).then_some(6))?;
        Ok(if by_ref {
            Action::PushBorrowed
        } else {
            Action::PushOwned
        })
    }
}

impl Intrinsics {
    pub(crate) fn word_receiver(&self, d: &l::Declaration) -> bool {
        let first = &d.signature["inputs"][0]["Untagged"];
        let ty = first.get("Ref").map_or(first, |r| &r[1]["Untagged"]);
        self.vector
            .is_some_and(|id| ty["Adt"]["id"] == id && ty["Adt"]["generics"]["types"][0] == word())
    }

    pub(crate) fn word_action(&self, source: &l::Source, d: &l::Declaration) -> Result<Action> {
        let vector = vector(self.vector.ok_or(ROOT)?, word());
        let b = &d.body["Structured"];
        let args = b["locals"]["arg_count"].as_u64().ok_or(ROOT)? as usize;
        let slots = b["locals"]["locals"].as_array().ok_or(ROOT)?;
        let s = kinds(&b["body"])?;
        let by_ref = d.signature["inputs"][0]["Untagged"].get("Ref").is_some();
        let read = d.signature["output"] == word();
        let unit = match (args, by_ref) {
            (1 | 2, _) if read => {
                s.get(3).ok_or(ROOT)?["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["ty"]
                    .clone()
            }
            (2, _) => slots.get(if by_ref { 0 } else { 3 }).ok_or(ROOT)?["ty"].clone(),
            _ => return Err(ROOT.into()),
        };
        let (types, mutable, regions, sig) = if read {
            let arg = if by_ref {
                loan(&vector, json!({"Var":{"Free":0}}), "Shared")
            } else {
                vector.clone()
            };
            let mut types = vec![
                word(),
                if by_ref {
                    loan(&vector, json!({"Body":1}), "Shared")
                } else {
                    vector.clone()
                },
            ];
            let mut mutable = vec![true, false];
            let index = word();
            let mut inputs = vec![&arg];
            if args == 2 {
                types.push(index.clone());
                inputs.push(&index);
                mutable.push(false);
            }
            types.extend([
                loan(&word(), json!({"Body":if by_ref {3}else{1}}), "Shared"),
                loan(&vector, json!({"Body":if by_ref {4}else{3}}), "Shared"),
            ]);
            if args == 2 {
                types.extend([size(), word()]);
            }
            mutable.resize(types.len(), true);
            (
                types,
                mutable,
                if by_ref { 9 } else { 10 },
                nominals::signature(&inputs, &word()),
            )
        } else if by_ref {
            let arg = loan(&vector, json!({"Var":{"Free":0}}), "Mut");
            (
                vec![
                    unit.clone(),
                    loan(&vector, json!({"Body":1}), "Mut"),
                    word(),
                    loan(&vector, json!({"Body":2}), "Mut"),
                    word(),
                ],
                vec![true, false, false, true, true],
                7,
                nominals::signature(&[&arg, &word()], &unit),
            )
        } else {
            (
                vec![
                    vector.clone(),
                    vector.clone(),
                    word(),
                    unit.clone(),
                    loan(&vector, json!({"Body":1}), "Mut"),
                    word(),
                ],
                vec![true, true, false, false, true, true],
                8,
                nominals::signature(&[&vector, &word()], &vector),
            )
        };
        if !canonical_unit(source, &unit)
            || d.signature != sig
            || serde_json::to_value(&d.generics).ok() != Some(nominals::binders(by_ref))
            || b["bound_body_regions"] != regions
            || slots.len() != types.len()
            || slots.iter().enumerate().any(|(i, slot)| {
                slot["index"] != i
                    || slot["ty"] != types[i]
                    || slot["mutable"] != mutable[i]
                    || slot["borrowck_constraints"] != json!([])
                    || slot.get("drop_flag_for") != Some(&Value::Null)
            })
        {
            return Err(ROOT.into());
        }
        let frame = Frame {
            intrinsics: self,
            vector,
            unit,
            copy: readonly_host_leaf::copy_u32(source)?,
            args,
        };
        if read {
            frame.read(&s, by_ref)
        } else {
            frame.push(&s, by_ref)
        }
    }
}
