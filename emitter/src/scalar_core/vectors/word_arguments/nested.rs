//! One owned outer vector and a shared reborrow of its selected inner
//! vector. Both Index calls unwind through the original outer vector.
use super::*;

impl Intrinsics {
    pub(crate) fn nested_element(&self, d: &l::Declaration) -> Option<Element> {
        let outer = &d.signature["inputs"][0];
        let id = self.vector?;
        [Element::U32, Element::Bool]
            .into_iter()
            .find(|t| *outer == vector(id, vector(id, scalar(*t))))
    }

    pub(crate) fn nested_action(
        &self,
        source: &l::Source,
        d: &l::Declaration,
        ty: Element,
    ) -> Result<Action> {
        let id = self.vector.ok_or(ROOT)?;
        let leaf = scalar(ty);
        let inner = vector(id, leaf.clone());
        let outer = vector(id, inner.clone());
        let body = &d.body["Structured"];
        let steps = kinds(&body["body"])?;
        let [
            _,
            _,
            _,
            _,
            _,
            borrow,
            first,
            _,
            _,
            second,
            _,
            _,
            _,
            _,
            drop,
            _,
            _,
        ] = steps.as_slice()
        else {
            return Err(FLOW.into());
        };
        let unit = &borrow["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["ty"];
        if body["locals"]["arg_count"] != 1 || !canonical_unit(source, unit) {
            return Err(ROOT.into());
        }
        let shared = |value, region: u32| loan(value, json!({"Body":region}), "Shared");
        let types = [
            leaf.clone(),
            outer.clone(),
            shared(&leaf, 1),
            shared(&inner, 3),
            shared(&inner, 4),
            shared(&outer, 6),
        ];
        check_layout(
            d,
            &types,
            &[true, false, true, true, false, true],
            17,
            nominals::signature(&[&outer], &leaf),
            false,
        )?;
        let at = |i| slot(i, &types[i]);
        let deref = |i, t: &Value| json!({"kind":{"Projection":[at(i),"Deref"]},"ty":t});
        let copy = match ty {
            Element::U32 => readonly_host_leaf::copy_u32(source)?,
            Element::Bool => readonly_host_leaf::copy_bool(source)?,
        };
        if steps
            != [
                &live(0),
                &live(2),
                &live(3),
                &live(4),
                &live(5),
                &borrowed(at(5), at(1), "Shared", unit),
                *first,
                &borrowed(at(3), deref(4, &inner), "Shared", unit),
                &dead(5),
                *second,
                &copied(at(0), deref(2, &leaf), &copy),
                &dead(4),
                &dead(3),
                &dead(2),
                *drop,
                &dead(1),
                &json!("Return"),
            ]
        {
            return Err(FLOW.into());
        }
        let frame = Frame {
            intrinsics: self,
            vector: outer,
            element: inner.clone(),
            args: 1,
        };
        let first = frame.index_site(
            first,
            IndexSite {
                element: &inner,
                region: 10,
                cleanup: Some(11),
                dynamic: false,
            },
            at(5),
            at(4),
        )?;
        let second = frame.index_site(
            second,
            IndexSite {
                element: &leaf,
                region: 15,
                cleanup: Some(11),
                dynamic: false,
            },
            at(3),
            at(2),
        )?;
        frame.release(drop, 16, false)?;
        let (Action::Read(outer), Action::Read(inner)) = (first, second) else {
            return Err(CALL.into());
        };
        Ok(Action::Nested { outer, inner })
    }
}
