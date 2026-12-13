//! Authenticate each short two-phase loan independently. A dropped
//! intermediate Unit and a tail call have distinct Charon layouts.
use super::*;
use core_ir::word_vectors::PushSeries;

impl Frame<'_> {
    pub(super) fn series(
        &self,
        source: &l::Source,
        d: &l::Declaration,
        steps: &[&Value],
        copy: &Value,
        count: usize,
    ) -> Result<Action> {
        let args = self.args;
        let places = d.body["Structured"]["locals"]["locals"]
            .as_array()
            .ok_or(ROOT)?;
        // There is one scalar copy and one fresh receiver loan per call.
        // Only the final call may assign the return place directly.
        if args < 2 || args > places.len() || count < 2 || args - 1 > count {
            return Err(ROOT.into());
        }
        let result = &d.signature["output"];
        let remove = *result == self.element;
        let pushes = count - usize::from(remove);
        let tail = !remove && places.len() == args + 3 * count;
        if (remove && places.len() != args + 3 * pushes + 2)
            || (!remove && !tail && places.len() != args + 3 * count + 1)
        {
            return Err(ROOT.into());
        }
        let unit = if remove {
            &places[args + 1]["ty"]
        } else {
            result
        };
        if !canonical_unit(source, unit) {
            return Err(ROOT.into());
        }
        let formal = loan(&self.vector, json!({"Var":{"Free":0}}), "Mut");
        let local = loan(&self.vector, json!({"Body":1}), "Mut");
        let mut inputs = vec![&self.element; args];
        inputs[0] = &formal;
        let mut types = vec![result.clone(), local.clone()];
        types.resize(args + 1, self.element.clone());
        let mut mutable = vec![false; args + 1];
        mutable[0] = true;
        let place = json!({"kind":{"Projection":[slot(1,&local),"Deref"]},"ty":self.vector});
        let mut order = Vec::new();
        let mut actual = steps.iter().copied();
        if actual.next() != Some(&live(0)) {
            return Err(FLOW.into());
        }
        for i in 0..pushes {
            let direct = tail && i + 1 == count;
            let dest = if direct { 0 } else { types.len() };
            if !direct {
                types.push(unit.clone());
                mutable.push(false);
                if actual.next() != Some(&live(dest)) {
                    return Err(FLOW.into());
                }
            }
            let receiver_id = types.len();
            let value_id = receiver_id + 1;
            let borrow_ty = loan(&self.vector, json!({"Body":2+i}), "Mut");
            let receiver = slot(receiver_id, &borrow_ty);
            let value = slot(value_id, &self.element);
            types.extend([borrow_ty, self.element.clone()]);
            mutable.extend([true, true]);
            if actual.next() != Some(&live(receiver_id))
                || actual.next()
                    != Some(&borrowed(
                        receiver.clone(),
                        place.clone(),
                        "TwoPhaseMut",
                        unit,
                    ))
                || actual.next() != Some(&live(value_id))
            {
                return Err(FLOW.into());
            }
            let assign = actual.next().ok_or(FLOW)?;
            let param = assign["Assign"][1]["Use"][0]["Copy"][0]["kind"]["Local"]
                .as_u64()
                .and_then(|x| usize::try_from(x).ok())
                .ok_or(FLOW)?;
            if !(2..=args).contains(&param)
                || *assign != copied(value.clone(), slot(param, &self.element), copy)
            {
                return Err(FLOW.into());
            }
            order.push(param - 2);
            let invoke = actual.next().ok_or(FLOW)?;
            self.check_push(invoke, slot(dest, unit), 5 + count + 3 * i, receiver, value)?;
            self.on_failure(&invoke["Call"], None)?;
            if actual.next() != Some(&dead(value_id))
                || actual.next() != Some(&dead(receiver_id))
                || (!direct && actual.next() != Some(&dead(dest)))
            {
                return Err(FLOW.into());
            }
        }
        // A terminal remove takes a fresh two-phase loan and writes
        // the element directly to the return place. No push uses it.
        let removal = if remove {
            let id = types.len();
            let borrow_ty = loan(&self.vector, json!({"Body":count+1}), "Mut");
            let receiver = slot(id, &borrow_ty);
            types.push(borrow_ty);
            mutable.push(true);
            if actual.next() != Some(&live(id))
                || actual.next() != Some(&borrowed(receiver.clone(), place, "TwoPhaseMut", unit))
            {
                return Err(FLOW.into());
            }
            let index = self.check_remove(
                source,
                actual.next().ok_or(FLOW)?,
                receiver,
                4 * count + 3,
                None,
            )?;
            if actual.next() != Some(&dead(id)) {
                return Err(FLOW.into());
            }
            Some(index)
        } else {
            None
        };
        if !tail && !remove {
            let finish = json!({"Assign":[slot(0,unit),{"Aggregate":[{"Adt":[unit["Untagged"]["Adt"],null,null]},[]]}]});
            if actual.next() != Some(&finish) {
                return Err(FLOW.into());
            }
        }
        for i in (1..=args).rev() {
            if actual.next() != Some(&dead(i)) {
                return Err(FLOW.into());
            }
        }
        if actual.next() != Some(&json!("Return")) || actual.next().is_some() {
            return Err(FLOW.into());
        }
        let regions = u32::try_from(4 * count + 3 + usize::from(remove)).map_err(|_| ROOT)?;
        check_layout(
            d,
            &types,
            &mutable,
            regions,
            nominals::signature(&inputs, result),
            true,
        )?;
        let series = match removal {
            Some(index) => PushSeries::then_remove(args - 1, order, index),
            None => PushSeries::new(args - 1, order),
        };
        Ok(Action::PushSeries(series.ok_or(FLOW)?))
    }
}
