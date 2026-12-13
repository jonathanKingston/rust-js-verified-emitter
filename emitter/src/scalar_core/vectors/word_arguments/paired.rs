//! Two checked reads. The second call borrows the original receiver
//! again, even if its literal index is identical to the first.
use super::*;
use core_ir::Arithmetic;

impl Frame<'_> {
    pub(super) fn paired(
        &self,
        source: &l::Source,
        d: &l::Declaration,
        steps: &[&Value],
    ) -> Result<Action> {
        let formal = loan(&self.vector, json!({"Var":{"Free":0}}), "Shared");
        let local = loan(&self.vector, json!({"Body":1}), "Shared");
        let arg = slot(1, &local);
        let place = json!({"kind":{"Projection":[arg,"Deref"]},"ty":self.vector});
        let value = word();
        let mut types = vec![value.clone(), local];
        let mut expected = vec![live(0), live(8)];
        let unit = &steps.get(5).ok_or(FLOW)?["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]
            ["ty"];
        if !canonical_unit(source, unit) {
            return Err(ROOT.into());
        }
        let copy = readonly_host_leaf::copy_u32(source)?;
        let mut indices = [0; 2];
        for (i, index) in indices.iter_mut().enumerate() {
            let dest = types.len();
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
            let invoke = *steps.get(expected.len()).ok_or(FLOW)?;
            let site = IndexSite {
                element: &value,
                region: 10 + 3 * i,
                cleanup: None,
                operand: IndexOperand::PairedLiteral,
            };
            let Action::Read(n) = self.index_site(invoke, site, receiver, item.clone())? else {
                return Err(CALL.into());
            };
            *index = n;
            let element = json!({"kind":{"Projection":[item,"Deref"]},"ty":value});
            expected.extend([
                invoke.clone(),
                copied(slot(dest, &value), element, &copy),
                dead(dest + 2),
            ]);
        }
        types.push(value.clone());
        check_layout(
            d,
            &types,
            &[true, false, true, true, true, true, true, true, true],
            14,
            nominals::signature(&[&formal], &value),
            true,
        )?;
        let op = &steps.get(expected.len()).ok_or(FLOW)?["Assign"][1]["BinaryOp"][0];
        let arithmetic = if *op == json!({"Add":"Panic"}) {
            Arithmetic::Add
        } else if *op == json!({"Sub":"Panic"}) {
            Arithmetic::Sub
        } else if *op == json!({"Mul":"Panic"}) {
            Arithmetic::Mul
        } else {
            return Err(FLOW.into());
        };
        let lhs = json!({"Copy":[slot(2,&value),copy]});
        let rhs = json!({"Copy":[slot(5,&value),copy]});
        expected.extend([
            json!({"Assign":[slot(8,&value),{"BinaryOp":[op,lhs,rhs]}]}),
            json!({"Assign":[slot(0,&value),{"Use":[{"Move":slot(8,&value)},"Yes"]}]}),
            dead(6),
            dead(5),
            dead(3),
            dead(2),
            dead(8),
            dead(1),
            json!("Return"),
        ]);
        if steps.iter().copied().ne(expected.iter()) {
            return Err(FLOW.into());
        }
        Ok(Action::ReadPair {
            left: indices[0],
            right: indices[1],
            op: arithmetic,
        })
    }
}
