//! The success continuation keeps the original element. Failure consumes
//! only a checked promoted literal and terminates before the first write.
use super::*;
use crate::scalar_core::literal_panic;

pub(in crate::scalar_core::render_header) struct Failure<'s> {
    args: l::Id,
    message: l::Id,
    make: &'s Value,
    panic: &'s Value,
    release: &'s Value,
}
impl Failure<'_> {
    pub(in crate::scalar_core::render_header) fn slots(&self, markup: l::Id) -> [l::Id; 4] {
        [self.args, 1, markup, self.message]
    }
    pub(in crate::scalar_core::render_header) fn check(
        &self,
        cx: &Context<'_, '_>,
        frame: &Frame<'_>,
        out: &Value,
        slots: &[l::Id],
    ) -> Result<()> {
        for edge in [self.make, self.panic] {
            cleanup(cx, frame, edge, out, slots)?;
        }
        frame.end_storage(self.release, slots, &json!("UnwindResume"))
    }
}
pub(in crate::scalar_core::render_header) fn check<'s>(
    cx: &Context<'_, 's>,
    frame: &Frame<'s>,
    decl: &'s l::Declaration,
    steps: &mut Steps<'s>,
    create: &Call<'s>,
    host: l::Id,
) -> Result<(&'s Value, Failure<'s>)> {
    let element = frame.ty(0)?;
    mapping::check(cx, create, host, element, None, None)?;
    let [mut ok, mut err] = lookup::option_arms(steps.next()?, create.out)?;
    ok.done()?;
    let (literal, _) = frame.literal(err.next()?, cx.records)?;
    let make = frame.call(err.next()?, &[move_(literal)], 1)?;
    let panic = &err.next()?["kind"]["Panic"];
    require(panic["call"]["args"] == json!([move_(make.out)]))?;
    err.done()?;
    let body: l::StructuredBody = serde_json::from_value(frame.raw.clone()).map_err(|_| SHAPE)?;
    let plan =
        literal_panic::Plan::build(&body, cx.source, &decl.body, &cx.declarations, cx.records)?;
    let switches = body
        .body
        .statements
        .iter()
        .filter_map(|s| match &s.kind {
            l::StatementKind::Switch(s) => Some(&s.branches),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [branches] = switches.as_slice() else {
        return Err(SHAPE.into());
    };
    let [
        ..,
        l::Statement {
            kind: l::StatementKind::Call(ctor),
        },
        l::Statement {
            kind: l::StatementKind::Panic(end),
        },
    ] = branches[1].statements.as_slice()
    else {
        return Err(SHAPE.into());
    };
    require(plan.constructor(ctor) && plan.panic(end))?;
    let payload = frame.use_(
        steps.next()?,
        move_(&project(create.out, json!({"Field":[0,0]}), element)),
        element,
    )?;
    let node = frame.use_(steps.next()?, move_(payload), element)?;
    let release = &steps.next()?["kind"];
    require(&release["Drop"]["place"] == create.out)?;
    optional_drops::check_result_release(&body, cx.records, frame.bound, release)?;
    Ok((
        node,
        Failure {
            args: local(make.out)?,
            message: local(literal)?,
            make: make.unwind,
            panic: &panic["on_unwind"],
            release: &release["Drop"]["on_unwind"],
        },
    ))
}
