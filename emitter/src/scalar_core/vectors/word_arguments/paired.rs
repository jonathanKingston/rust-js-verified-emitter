//! Two checked reads. The second call borrows the original receiver
//! again, even if its literal index is identical to the first.
use super::*;
use core_ir::{
    Arithmetic,
    word_vectors::{IndexedPair, ReadIndex},
};

impl Frame<'_> {
    pub(super) fn paired(
        &self,
        source: &l::Source,
        d: &l::Declaration,
        steps: &[&Value],
        kind: Element,
        result: Option<usize>,
    ) -> Result<Action> {
        let formal = loan(&self.vector, json!({"Var":{"Free":0}}), "Shared");
        let local = loan(&self.vector, json!({"Body":1}), "Shared");
        let arg = slot(1, &local);
        let place = json!({"kind":{"Projection":[arg,"Deref"]},"ty":self.vector});
        let value = self.element.clone();
        let index_ty = word();
        let mut types = vec![value.clone(), local];
        let arity = self.args - 1;
        let mut inputs = vec![&formal];
        for _ in 0..arity {
            types.push(index_ty.clone());
            inputs.push(&index_ty);
        }
        let mut expected = vec![live(0)];
        expected.extend(result.map(live));
        let unit = &steps.get(expected.len() + 3).ok_or(FLOW)?["Assign"][1]["Ref"]["ptr_metadata"]
            ["Const"]["Untagged"]["ty"];
        if !canonical_unit(source, unit) {
            return Err(ROOT.into());
        }
        let copy = witness(source, kind)?;
        let mut indices = [ReadIndex::Literal(0); 2];
        let mut captures = [0; 2];
        for (i, index) in indices.iter_mut().enumerate() {
            let dest = types.len();
            captures[i] = dest;
            let temp = loan(&value, json!({"Body":3+2*i}), "Shared");
            let borrow = loan(&self.vector, json!({"Body":4+2*i}), "Shared");
            let item = slot(dest + 1, &temp);
            let receiver = slot(dest + 2, &borrow);
            types.extend([value.clone(), temp, borrow]);
            expected.extend([
                live(dest),
                live(dest + 1),
                live(dest + 2),
                borrowed(receiver.clone(), place.clone(), "Shared", unit),
            ]);
            // Each dynamic index must copy an immutable u32 formal into
            // its own local and move the widened value into this call.
            let argument = if steps
                .get(expected.len())
                .is_some_and(|s| s.get("StorageLive").is_some())
            {
                let slot_id = steps.get(expected.len()+2).ok_or(FLOW)?["Assign"][1]["Use"][0]["Copy"][0]["kind"]["Local"]
                    .as_u64().and_then(|n| usize::try_from(n).ok())
                    .filter(|n| (2..=self.args).contains(n)).ok_or(FLOW)?;
                let widened = types.len();
                let original = widened + 1;
                types.extend([size(), index_ty.clone()]);
                expected.extend([
                    live(widened),
                    live(original),
                    copied(slot(original, &index_ty), slot(slot_id, &index_ty), &readonly_host_leaf::copy_u32(source)?),
                    json!({"Assign":[slot(widened,&size()),{"UnaryOp":[{"Cast":size()["Untagged"]},{"Move":slot(original,&index_ty)}]}]}),
                    dead(original),
                ]);
                Some((slot_id - 2, widened))
            } else {
                None
            };
            let invoke = *steps.get(expected.len()).ok_or(FLOW)?;
            let site = IndexSite {
                element: &value,
                region: 10 + 3 * i,
                cleanup: None,
                operand: IndexOperand::Paired {
                    widened: argument.map(|(_, n)| n),
                    result,
                },
            };
            *index = match (
                argument,
                self.index_site(invoke, site, receiver, item.clone())?,
            ) {
                (None, Action::Read(n)) => ReadIndex::Literal(n),
                (Some((position, _)), Action::ReadArgument) => ReadIndex::Argument(position),
                _ => return Err(CALL.into()),
            };
            let element = json!({"kind":{"Projection":[item,"Deref"]},"ty":value});
            expected.extend([invoke.clone(), copied(slot(dest, &value), element, &copy)]);
            if let Some((_, widened)) = argument {
                expected.push(dead(widened));
            }
            expected.push(dead(dest + 2));
        }
        if let Some(id) = result {
            if types.len() != id {
                return Err(FLOW.into());
            }
            types.push(value.clone());
        }
        let mut mutable = vec![true; types.len()];
        mutable[1..=self.args].fill(false);
        check_layout(
            d,
            &types,
            &mutable,
            14,
            nominals::signature(&inputs, &value),
            true,
        )?;
        let op = &steps.get(expected.len()).ok_or(FLOW)?["Assign"][1]["BinaryOp"][0];
        let mode = if kind == Element::F64 {
            "Wrap"
        } else {
            "Panic"
        };
        let arithmetic = if *op == json!({"Add":mode}) {
            Arithmetic::Add
        } else if *op == json!({"Sub":mode}) {
            Arithmetic::Sub
        } else if *op == json!({"Mul":mode}) {
            Arithmetic::Mul
        } else {
            return Err(FLOW.into());
        };
        let [lhs, rhs] = captures.map(|id| {
            if result.is_some() {
                json!({"Copy":[slot(id,&value),copy]})
            } else {
                json!({"Move":slot(id,&value)})
            }
        });
        expected
            .push(json!({"Assign":[slot(result.unwrap_or(0),&value),{"BinaryOp":[op,lhs,rhs]}]}));
        if let Some(id) = result {
            expected
                .push(json!({"Assign":[slot(0,&value),{"Use":[{"Move":slot(id,&value)},"Yes"]}]}));
        }
        for dest in captures.into_iter().rev() {
            expected.extend([dead(dest + 1), dead(dest)]);
        }
        expected.extend(result.map(dead));
        expected.extend((1..=self.args).rev().map(dead));
        expected.push(json!("Return"));
        if steps.iter().copied().ne(expected.iter()) {
            return Err(FLOW.into());
        }
        match indices {
            [ReadIndex::Literal(left), ReadIndex::Literal(right)] if arity == 0 => {
                Ok(Action::ReadPair {
                    left,
                    right,
                    op: arithmetic,
                })
            }
            _ => IndexedPair::new(arity, indices, arithmetic)
                .map(Action::IndexedPair)
                .ok_or_else(|| FLOW.into()),
        }
    }
}
