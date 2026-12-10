//! Source switch schema validation, shared by original-source admission and
//! actual lowering. This allocates no Core values, instructions or blocks.
use super::{Result, c, l, ty};
use std::collections::BTreeSet;

pub(super) enum SwitchPlan {
    Bool([usize; 2]), // false, true
    U32 {
        cases: Vec<(u32, usize)>,
        fallback: usize,
    },
}
pub(super) fn validate(switch: &l::Switch, subject: c::Type) -> Result<SwitchPlan> {
    if subject == c::Type::Bool {
        if switch
            .data
            .fallback
            .is_some_and(|arm| arm >= switch.branches.len())
        {
            return Err("unknown bool branch".into());
        }
        let mut arms = [None, None];
        for (tag, arm) in &switch.data.branches {
            let l::ConstantKind::Bool(value) = tag.get().kind else {
                return Err("scalar Core requires bool tags".into());
            };
            if ty(tag.get().ty.get())? != c::Type::Bool
                || arms[usize::from(value)].replace(*arm).is_some()
            {
                return Err("duplicate/mistyped bool tag".into());
            }
        }
        let mut selected = [0, 0];
        let mut used = BTreeSet::new();
        for (value, arm) in arms.into_iter().enumerate() {
            let arm = arm.or(switch.data.fallback).ok_or("missing bool arm")?;
            if arm >= switch.branches.len() {
                return Err("unknown bool branch".into());
            }
            selected[value] = arm;
            used.insert(arm);
        }
        if used.len() != switch.branches.len() {
            return Err("unselected LLBC branch".into());
        }
        return Ok(SwitchPlan::Bool(selected));
    }
    if subject != c::Type::UInt(c::UInt::U32) {
        return Err("scalar Core requires Boolean/u32 switch".into());
    }
    let fallback = switch.data.fallback.ok_or("u32 switch requires fallback")?;
    let mut used = BTreeSet::from([fallback]);
    let mut tags = BTreeSet::new();
    let mut cases = vec![];
    for (tag, arm) in &switch.data.branches {
        let l::ConstantKind::Integer(l::IntegerConstant::Unsigned(width, text)) = &tag.get().kind
        else {
            return Err("u32 switch requires unsigned tags".into());
        };
        if width != "U32" || ty(tag.get().ty.get())? != subject {
            return Err("mistyped u32 switch tag".into());
        }
        let value = text.parse::<u32>().map_err(|_| "invalid u32 switch tag")?;
        if !tags.insert(value) {
            return Err("duplicate u32 switch tag".into());
        }
        used.insert(*arm);
        cases.push((value, *arm));
    }
    if used.iter().any(|&arm| arm >= switch.branches.len()) || used.len() != switch.branches.len() {
        return Err("unknown or unselected u32 switch branch".into());
    }
    Ok(SwitchPlan::U32 { cases, fallback })
}
