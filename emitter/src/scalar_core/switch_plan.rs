//! Source switch schema validation, shared by original-source admission and
//! actual lowering. This allocates no Core values, instructions or blocks.
use super::{Result, c, l, ty};
use std::collections::BTreeSet;

pub(super) enum SwitchPlan {
    Bool([usize; 2]), // false, true
    Unsigned {
        kind: c::UInt,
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
    let (kind, width, name) = match subject {
        c::Type::UInt(c::UInt::U8) => (c::UInt::U8, "U8", "u8"),
        c::Type::UInt(c::UInt::U32) => (c::UInt::U32, "U32", "u32"),
        _ => return Err("scalar Core requires Boolean/u8/u32 switch".into()),
    };
    let fallback = switch
        .data
        .fallback
        .ok_or_else(|| format!("{name} switch requires fallback"))?;
    let mut used = BTreeSet::from([fallback]);
    let mut tags = BTreeSet::new();
    let mut cases = vec![];
    for (tag, arm) in &switch.data.branches {
        let l::ConstantKind::Integer(l::IntegerConstant::Unsigned(tag_width, text)) =
            &tag.get().kind
        else {
            return Err(format!("{name} switch requires unsigned tags"));
        };
        if tag_width != width || ty(tag.get().ty.get())? != subject {
            return Err(format!("mistyped {name} switch tag"));
        }
        let value = match kind {
            c::UInt::U8 => {
                if text.is_empty() || !text.bytes().all(|c| c.is_ascii_digit()) {
                    return Err("invalid u8 switch tag".into());
                }
                text.parse::<u8>()
                    .map(u32::from)
                    .map_err(|_| "invalid u8 switch tag")?
            }
            // Preserve the existing u32 parser and diagnostic contract.
            c::UInt::U32 => text.parse::<u32>().map_err(|_| "invalid u32 switch tag")?,
            c::UInt::Usize => unreachable!("usize switches are not admitted"),
        };
        if !tags.insert(value) {
            return Err(format!("duplicate {name} switch tag"));
        }
        used.insert(*arm);
        cases.push((value, *arm));
    }
    if used.iter().any(|&arm| arm >= switch.branches.len()) || used.len() != switch.branches.len() {
        return Err(format!("unknown or unselected {name} switch branch"));
    }
    Ok(SwitchPlan::Unsigned {
        kind,
        cases,
        fallback,
    })
}
