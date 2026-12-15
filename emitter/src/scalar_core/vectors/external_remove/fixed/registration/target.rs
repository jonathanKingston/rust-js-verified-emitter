//! Entry loans for private named event handlers. These proofs of call
//! shape do not grant ordinary mutable formal parameters to private helpers.
use super::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Body {
    Forward { callee: Id, flag: Option<bool> },
    ClearAndObserve { update: Id, observe: Id, flag: bool },
}

pub(super) fn check<'s>(
    source: &'s l::Source,
    target: Id,
    state: &'s Value,
    unit: &Value,
) -> Result<Body> {
    let d = declaration(source, target)?;
    let event = &d.signature["inputs"][1];
    let mut f = Frame::new(d, &[mutable(state), event.clone()], unit, None)?;
    let effect = f.live()?;
    let body = if f.ty(effect)? == unit {
        let state_arg = f.live()?;
        f.borrow(state_arg, f.deref(1)?, "TwoPhaseMut", unit)?;
        let event_arg = f.live()?;
        let held = f.live()?;
        f.borrow(held, f.place(2)?, "Shared", unit)?;
        f.borrow(event_arg, f.deref(held)?, "Shared", unit)?;
        let mut args = vec![f.moved(state_arg)?, f.moved(event_arg)?];
        let mut inputs = vec![mutable(state), shared(1, event)];
        let flag =
            f.peek()?["Call"]["call"]["args"][2]["Const"]["Untagged"]["kind"]["Bool"].as_bool();
        if let Some(flag) = flag {
            let ty = json!({"Untagged":{"Scalar":"Bool"}});
            args.push(json!({"Const":{"Untagged":{"kind":{"Bool":flag},"ty":ty}}}));
            inputs.push(ty);
        }
        let callee = f.call(effect, &args, 2, &[], None)?;
        ordinary(source, callee, &inputs.iter().collect::<Vec<_>>(), unit)?;
        f.dead(&[event_arg, state_arg, held, effect])?;
        Body::Forward { callee, flag }
    } else {
        // Same closed state layout as the constructor. Clear the option
        // before capturing the child, then reborrow the parent afresh.
        let (_, fields) = product(source, state)?;
        let [child, optional, _] = fields else {
            return Err(SHAPE.into());
        };
        let child = &child["ty"];
        let optional = &optional["ty"];
        require(f.ty(effect)? == optional, SITE)?;
        assign(
            &mut f,
            effect,
            json!({"Aggregate":[{"Adt":[optional["Untagged"]["Adt"],0,null]},[]]}),
        )?;
        let dest = same_path(f.deref(1)?, json!({"Field":[null,1]}), optional);
        require(
            *f.next()? == json!({"Assign":[dest,{"Use":[f.moved(effect)?,"Yes"]}]}),
            SITE,
        )?;
        f.dead(&[effect])?;
        let effect = f.live()?;
        let arg = f.live()?;
        let held = f.live()?;
        let projection = same_path(f.deref(1)?, json!({"Field":[null,0]}), child);
        f.borrow(held, projection, "Mut", unit)?;
        f.borrow(arg, f.deref(held)?, "TwoPhaseMut", unit)?;
        require(f.ty(effect)? == unit, SITE)?;
        let update = f.call(effect, &[f.moved(arg)?], 1, &[], None)?;
        ordinary(source, update, &[&mutable(child)], unit)?;
        f.dead(&[arg, held, effect])?;
        let effect = f.live()?;
        let arg = f.live()?;
        f.borrow(arg, f.deref(1)?, "Shared", unit)?;
        require(f.ty(effect)? == unit, SITE)?;
        let flag = f.peek()?["Call"]["call"]["args"][1]["Const"]["Untagged"]["kind"]["Bool"]
            .as_bool()
            .ok_or(SITE)?;
        let ty = json!({"Untagged":{"Scalar":"Bool"}});
        let constant = json!({"Const":{"Untagged":{"kind":{"Bool":flag},"ty":ty}}});
        let observe = f.call(effect, &[f.moved(arg)?, constant], 1, &[], None)?;
        ordinary(source, observe, &[&shared(0, state), &ty], unit)?;
        f.dead(&[arg, effect])?;
        Body::ClearAndObserve {
            update,
            observe,
            flag,
        }
    };
    f.unit(unit)?;
    f.dead(&[2, 1])?;
    f.finish()?;
    Ok(body)
}
