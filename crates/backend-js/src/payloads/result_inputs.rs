//! A live public Result is a JS object, never a raw exported Core Result.
//! Capture one receiver, run its structural guard, then let the checked
//! scalar kernel choose the arm and request each fresh field observation.
use super::*;
use core_ir::{
    ResultArm,
    result_inputs::{Entry, Observation},
};
use js_tooling::SchemaType;

fn schema(ty: Type) -> Result<SchemaType> {
    match ty {
        Type::Bool => Ok(SchemaType::Bool),
        Type::I32 => Ok(SchemaType::I32),
        Type::UInt(UInt::U32) => Ok(SchemaType::U32),
        _ => Err(REFUSE),
    }
}
fn field(arm: ResultArm) -> &'static str {
    match arm {
        ResultArm::Ok => "ok",
        ResultArm::Err => "err",
    }
}

fn observe(
    m: &mut ModuleBuilder,
    receiver: &Symbol,
    root: &Entry,
    arm: ResultArm,
    body: &mut Vec<Stmt>,
) -> Result<Expr> {
    let key = m.admit_schema_field(field(arm));
    let value = m.symbol("observed")?;
    body.push(Stmt::constant(
        &value,
        Expr::schema_field_read(receiver, &key),
    ));
    let ty = root.layout().payload(arm);
    body.push(check(if ty == Type::Unit {
        equal(Expr::local(&value), Expr::unit())
    } else {
        schema(ty)?.predicate(&value)
    }));
    Ok(Expr::local(&value))
}

fn guard_arm(
    m: &mut ModuleBuilder,
    receiver: &Symbol,
    root: &Entry,
    arm: ResultArm,
) -> Result<Vec<Stmt>> {
    let mut body = vec![];
    if arm == ResultArm::Err {
        let key = m.admit_schema_field(field(arm));
        body.push(check(Expr::schema_path_has_own(receiver, &[], &key)));
    }
    let times = match root.layout().payload(arm) {
        Type::Bool | Type::Unit => 1,
        Type::UInt(UInt::U32) => 3,
        // Integer, lower bound, upper bound and the signed-zero test.
        Type::I32 => 4,
        _ => return Err(REFUSE),
    };
    for _ in 0..times {
        observe(m, receiver, root, arm, &mut body)?;
    }
    Ok(body)
}

pub fn lower(roots: &[Entry]) -> Result<GeneratedModule> {
    section(ModuleBuilder::new(), roots)?.finish()
}

pub(crate) fn section(mut m: ModuleBuilder, roots: &[Entry]) -> Result<Section> {
    let profile = roots.first().ok_or(REFUSE)?.core().profile();
    let mut decls = vec![];
    let mut exports = vec![];
    let ok = m.admit_schema_field("ok");
    for root in roots {
        let unit = root.core();
        if unit.profile() != profile {
            return Err(REFUSE);
        }
        let entry = m.symbol("entry")?;
        let receiver = m.symbol("result")?;
        let tag = || Expr::schema_path_has_own(&receiver, &[], &ok);
        let mut body = vec![live::object(&receiver)];
        exact_size(&mut m, &receiver, 1, &mut body)?;
        body.push(Stmt::if_else(
            tag(),
            guard_arm(&mut m, &receiver, root, ResultArm::Ok)?,
            guard_arm(&mut m, &receiver, root, ResultArm::Err)?,
        ));
        // The public guard precedes scalar checks. A throwing receiver
        // getter wins over a malformed later argument, before dispatch.
        let mut parameters = vec![receiver.clone()];
        let mut arguments = vec![];
        for ty in &unit.functions()[0].ir().parameters {
            let value = m.symbol("argument")?;
            body.push(match ty {
                Type::Bool => Stmt::check_bool(&value),
                Type::I32 => Stmt::check_i32(&value),
                Type::UInt(UInt::U32) => Stmt::check_u32(&value),
                _ => return Err(REFUSE),
            });
            arguments.push(Expr::local(&value));
            parameters.push(value);
        }
        let mut targets = host_imports::Targets {
            entries: BTreeMap::new(),
            wire: false,
            external: false,
            lengths: Default::default(),
        };
        for (i, &effect) in root.effects().iter().enumerate() {
            let op = m.symbol("observe")?;
            let mut steps = vec![];
            let value = match effect {
                Observation::IsOk => tag(),
                Observation::Field(arm) => observe(&mut m, &receiver, root, arm, &mut steps)?,
            };
            steps.push(Stmt::return_(value));
            body.push(Stmt::function(&op, vec![], steps));
            targets
                .entries
                .insert(i, host_imports::Target::LivePayload(op));
        }
        let kernel = scoped_kernel(&mut m, &unit.functions()[0], &mut body, &targets)?;
        body.push(Stmt::return_(Expr::call(Expr::local(&kernel), arguments)));
        decls.push(Stmt::function(&entry, parameters, body));
        exports.push((unit.exports()[0].name.clone(), entry));
    }
    Ok(Section {
        builder: m,
        body: vec![Stmt::function_group(decls)],
        exports,
    })
}
