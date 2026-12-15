//! A shared borrow of a named vector field, followed by one Index and Copy.
use super::*;

impl Intrinsics {
    // A routing hint only. The full nominal field type, body and method
    // witnesses remain mandatory in field_action.
    pub(crate) fn vector_field(&self, source: &l::Source, d: &l::Declaration) -> Option<Element> {
        let input = &d.signature["inputs"][0]["Untagged"]["Ref"];
        if input[2] != "Shared" || d.signature["inputs"].as_array()?.len() != 1 {
            return None;
        }
        let (_, [field]) = nominals::product(source, &input[1]).ok()? else {
            return None;
        };
        let id = self.vector?;
        [Element::U32, Element::Bool].into_iter().find(|&kind| {
            field["ty"] == vector(id, scalar(kind)) && d.signature["output"] == scalar(kind)
        })
    }

    pub(crate) fn field_action(
        &self,
        source: &l::Source,
        d: &l::Declaration,
        kind: Element,
    ) -> Result<(Action, String)> {
        let product = &d.signature["inputs"][0]["Untagged"]["Ref"][1];
        let (decl, [field]) = nominals::product(source, product)? else {
            return Err(ROOT.into());
        };
        let element = scalar(kind);
        let vector = vector(self.vector.ok_or(ROOT)?, element.clone());
        if !decl.item_meta.attr_info.public
            || field["is_positional"] != false
            || field["attr_info"]["public"] != true
            || !field["attr_info"]["rename"].is_null()
            || field["ty"] != vector
        {
            return Err(ROOT.into());
        }
        let label = field["name"].as_str().ok_or(ROOT)?;
        let arg = loan(product, json!({"Var":{"Free":0}}), "Shared");
        let local = loan(product, json!({"Body":1}), "Shared");
        let result = loan(&element, json!({"Body":3}), "Shared");
        let borrow = loan(&vector, json!({"Body":5}), "Shared");
        check_layout(
            d,
            &[
                element.clone(),
                local.clone(),
                result.clone(),
                borrow.clone(),
            ],
            &[true, false, true, true],
            10,
            nominals::signature(&[&arg], &element),
            true,
        )?;
        let body = &d.body["Structured"];
        if body["locals"]["arg_count"] != 1 {
            return Err(ROOT.into());
        }
        let steps = kinds(&body["body"])?;
        let [_, _, _, assignment, invoke, _, _, _, _, _] = steps.as_slice() else {
            return Err(FLOW.into());
        };
        let unit = &assignment["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["ty"];
        if !canonical_unit(source, unit) {
            return Err(ROOT.into());
        }
        let object = json!({"kind":{"Projection":[slot(1,&local),"Deref"]},"ty":product});
        let place = json!({"kind":{"Projection":[object,{"Field":[null,0]}]},"ty":vector});
        let item = slot(2, &result);
        let receiver = slot(3, &borrow);
        let read = json!({"kind":{"Projection":[item,"Deref"]},"ty":element});
        let expected = [
            live(0),
            live(2),
            live(3),
            borrowed(receiver.clone(), place, "Shared", unit),
            (*invoke).clone(),
            copied(slot(0, &element), read, &witness(source, kind)?),
            dead(3),
            dead(2),
            dead(1),
            json!("Return"),
        ];
        if steps.iter().copied().ne(expected.iter()) {
            return Err(FLOW.into());
        }
        let frame = Frame {
            intrinsics: self,
            vector,
            element,
            args: 1,
        };
        let action = frame.index_site(
            invoke,
            IndexSite {
                element: &frame.element,
                region: 9,
                cleanup: None,
                operand: IndexOperand::Literal,
            },
            receiver,
            item,
        )?;
        Ok((action, label.to_owned()))
    }
}
