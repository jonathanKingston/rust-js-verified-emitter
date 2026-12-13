//! Checked match on an owned Option<Vec<u32>>. The absent arm returns a
//! literal. The present arm moves the sole payload and copies one element.
use super::*;
use crate::scalar_core::optional_drops;

impl Intrinsics {
    pub(crate) fn optional_word(&self, d: &l::Declaration, option: Option<l::Id>) -> bool {
        let (Some(vec_id), Some(id)) = (self.vector, option) else {
            return false;
        };
        let payload = vector(vec_id, word());
        let adt = json!({"Untagged":{"Adt":{"id":id,"generics":super::super::args(payload),"builtin":null}}});
        d.signature["inputs"] == json!([adt]) && d.signature["output"] == word()
    }

    pub(crate) fn optional_read(
        &self,
        source: &l::Source,
        d: &l::Declaration,
    ) -> Result<(Action, u32)> {
        let id = l::option_schema::identify(source)?;
        if !self.optional_word(d, id) {
            return Err(ROOT.into());
        }
        let ty = &d.signature["inputs"][0];
        let l::Untagged::Untagged(l::Type::Adt(option)) =
            serde_json::from_value(ty.clone()).map_err(|_| ROOT)?
        else {
            return Err(ROOT.into());
        };
        let vec_ty = vector(self.vector.ok_or(ROOT)?, word());
        let item_ty = loan(&word(), json!({"Body":1}), "Shared");
        let loan_ty = loan(&vec_ty, json!({"Body":3}), "Shared");
        check_layout(
            d,
            &[
                word(),
                ty.clone(),
                vec_ty.clone(),
                item_ty.clone(),
                loan_ty.clone(),
            ],
            &[true, false, false, true, true],
            12,
            nominals::signature(&[ty], &word()),
            false,
        )?;
        let b = &d.body["Structured"];
        if b["locals"]["arg_count"] != 1 {
            return Err(ROOT.into());
        }
        let steps = kinds(&b["body"])?;
        let [start, select, release, end, ret] = steps.as_slice() else {
            return Err(FLOW.into());
        };
        let owner = slot(1, ty);
        let sw = &select["Switch"];
        let tag = |n: usize| {
            json!({"Untagged":{"kind":{"Discriminant":[ty["Untagged"]["Adt"],n]},
                    "ty":{"Untagged":{"Scalar":{"Integer":{"Signed":"Isize"}}}}}})
        };
        if **start != live(0)
            || **end != dead(1)
            || **ret != "Return"
            || **select
                != json!({"Switch":{"data":{"scrutinee":{"Discriminant":owner},
                "branches":[[tag(0),0],[tag(1),1]],"fallback":null},"branches":sw["branches"]}})
        {
            return Err(FLOW.into());
        }
        let [none, some] = sw["branches"].as_array().ok_or(FLOW)?.as_slice() else {
            return Err(FLOW.into());
        };
        let absent = kinds(none)?;
        let [literal] = absent.as_slice() else {
            return Err(FLOW.into());
        };
        let n = literal["Assign"][1]["Use"][0]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"]
            [1]
        .as_str()
        .and_then(|s| s.parse::<u32>().ok())
        .ok_or(FLOW)?;
        let value = json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32",n.to_string()]}},"ty":word()}}});
        if **literal != json!({"Assign":[slot(0,&word()),{"Use":[value,"Yes"]}]}) {
            return Err(FLOW.into());
        }

        let body = kinds(some)?;
        let [_, _, _, _, borrow, invoke, _, _, _, drop_vec, _] = body.as_slice() else {
            return Err(FLOW.into());
        };
        let unit = &borrow["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["ty"];
        if !canonical_unit(source, unit) {
            return Err(ROOT.into());
        }
        let vector_slot = slot(2, &vec_ty);
        let moved = json!({"kind":{"Projection":[owner,{"Field":[1,0]}]},"ty":vec_ty});
        let item = slot(3, &item_ty);
        let receiver = slot(4, &loan_ty);
        let result = json!({"kind":{"Projection":[item,"Deref"]},"ty":word()});
        let expected = [
            live(2),
            json!({"Assign":[vector_slot,{"Use":[{"Move":moved},"Yes"]}]}),
            live(3),
            live(4),
            borrowed(receiver.clone(), vector_slot.clone(), "Shared", unit),
            (*invoke).clone(),
            copied(slot(0, &word()), result, &witness(source, Element::U32)?),
            dead(4),
            dead(3),
            (*drop_vec).clone(),
            dead(2),
        ];
        if body.iter().copied().ne(expected.iter()) {
            return Err(FLOW.into());
        }

        let frame = Frame {
            intrinsics: self,
            vector: vec_ty,
            element: word(),
            args: 1,
        };
        let action = frame.index_invocation(
            invoke,
            &IndexSite {
                element: &frame.element,
                region: 8,
                cleanup: None,
                operand: IndexOperand::Literal,
            },
            receiver,
            item,
        )?;
        // The conditional owner is empty on both paths. On the present
        // path its moved vector still needs normal and unwind releases.
        let drops = optional_drops::Intrinsics::identify(source, id)?;
        let check_owner = |step: &Value, region: usize, unwinding: bool| -> Result<()> {
            let x = release_parts(step, &owner, region)?;
            drops.check_drop(&x["fn_ptr"], &x["kind"], &option, 12)?;
            frame.check_exit(&x["on_unwind"], unwinding)
        };
        let check_vec = |step: &Value, region: usize| -> Result<()> {
            let x = release_parts(step, &vector_slot, region)?;
            if !self.validate_drop_metadata(
                &serde_json::from_value(vector_slot.clone()).map_err(|_| CLEANUP)?,
                &x["fn_ptr"],
                &x["kind"],
            )? {
                return Err(CLEANUP.into());
            }
            Ok(())
        };
        check_owner(release, 4, false)?;
        check_vec(drop_vec, 10)?;
        let resume = |tail: &[&Value]| -> Result<()> {
            let [outer, end, exit] = tail else {
                return Err(CLEANUP.into());
            };
            if **end != dead(1) || **exit != "UnwindResume" {
                return Err(CLEANUP.into());
            }
            check_owner(outer, 11, true)
        };
        resume(&kinds(&drop_vec["Drop"]["on_unwind"])?)?;
        let cleanup = kinds(&invoke["Call"]["on_unwind"])?;
        let (inner, tail) = cleanup.split_first().ok_or(CLEANUP)?;
        check_vec(inner, 9)?;
        frame.check_exit(&inner["Drop"]["on_unwind"], true)?;
        resume(tail)?;
        Ok((action, n))
    }
}

fn release_parts<'a>(step: &'a Value, place: &Value, region: usize) -> Result<&'a Value> {
    let x = &step["Drop"];
    if *step
        != json!({"Drop":{"place":place,"fn_ptr":x["fn_ptr"],"kind":"Conditional","on_unwind":x["on_unwind"]}})
        || x["fn_ptr"]["generics"]["regions"] != json!([{"Body":region}])
    {
        return Err(CLEANUP.into());
    }
    Ok(x)
}
