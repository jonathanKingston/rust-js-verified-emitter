//! Fail-closed u32/Boolean structured LLBC → acyclic scalar Core IR.
use crate::llbc as l;
use core_ir as c;
use std::collections::BTreeMap;
type Result<T> = std::result::Result<T, String>;
type Env = BTreeMap<l::Id, (c::ValueId, c::Type)>;
fn ty(t: &l::Type) -> Result<c::Type> {
    match t {
        l::Type::Scalar(l::Scalar::Bool) => Ok(c::Type::Bool),
        l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(w))) if w == "U32" => {
            Ok(c::Type::UInt(c::UInt::U32))
        }
        _ => Err("scalar Core supports only u32/bool".into()),
    }
}

pub fn lower(decl: &l::Declaration) -> Result<c::ValidatedFunction> {
    if decl.generics.values().any(|v| !v.is_empty()) {
        return Err("scalar Core refuses generics".into());
    }
    let signature: l::Signature =
        serde_json::from_value(decl.signature.clone()).map_err(|e| e.to_string())?;
    if signature.is_variadic {
        return Err("scalar Core refuses variadic signatures".into());
    }
    let l::Body::Structured(body) =
        serde_json::from_value(decl.body.clone()).map_err(|e| e.to_string())?
    else {
        return Err("scalar Core requires structured body".into());
    };
    let mut locals = BTreeMap::new();
    for local in &body.locals.locals {
        if locals.insert(local.index, ty(local.ty.get())?).is_some() {
            return Err("duplicate LLBC local".into());
        }
    }
    let inputs: Vec<_> = signature
        .inputs
        .iter()
        .map(|t| ty(t.get()))
        .collect::<Result<_>>()?;
    let output = ty(signature.output.get())?;
    if body.locals.arg_count != inputs.len() || locals.get(&0) != Some(&output) {
        return Err("LLBC scalar signature/locals mismatch".into());
    }
    scan(&body.body)?;
    let mut lower = Lower {
        locals,
        next: 0,
        blocks: vec![],
    };
    let mut env = Env::new();
    let mut params = vec![];
    for (i, t) in inputs.iter().enumerate() {
        if lower.locals.get(&(i + 1)) != Some(t) {
            return Err("LLBC scalar parameter mismatch".into());
        }
        let v = lower.fresh();
        params.push((v, *t));
        env.insert(i + 1, (v, *t));
    }
    lower.blocks.push(None);
    lower.path(body.body.statements.iter().collect(), env, params, 0)?;
    let f = c::Function {
        parameters: inputs,
        result: output,
        blocks: lower
            .blocks
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or("unfinished scalar blocks")?,
    };
    f.validate(c::PointerWidth::Bits64)
        .map_err(|e| format!("Core validation: {e}"))
}
struct Lower {
    locals: BTreeMap<l::Id, c::Type>,
    next: usize,
    blocks: Vec<Option<c::Block>>,
}
impl Lower {
    fn fresh(&mut self) -> c::ValueId {
        let v = c::ValueId(self.next);
        self.next += 1;
        v
    }
    fn place(&self, p: &l::Place) -> Result<l::Id> {
        let l::PlaceKind::Local(id) = p.kind else {
            return Err("scalar Core refuses projections/references".into());
        };
        if self.locals.get(&id) != Some(&ty(p.ty.get())?) {
            return Err("LLBC place type mismatch".into());
        }
        Ok(id)
    }
    fn push(&mut self, op: c::Operation, out: &mut Vec<c::Instruction>) -> c::ValueId {
        let id = self.fresh();
        out.push(c::Instruction {
            result: id,
            operation: op,
        });
        id
    }
    fn operand(
        &mut self,
        o: &l::Operand,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        match o {
            l::Operand::Copy(p, _) | l::Operand::Move(p) => {
                let id = self.place(p)?;
                env.get(&id)
                    .copied()
                    .ok_or_else(|| format!("uninitialized scalar local {id}"))
            }
            l::Operand::Const(v) => {
                let v = v.get();
                let t = ty(v.ty.get())?;
                let value = match &v.kind {
                    l::ConstantKind::Bool(b) if t == c::Type::Bool => c::Value::Bool(*b),
                    l::ConstantKind::Integer(l::IntegerConstant::Unsigned(w, n))
                        if w == "U32" && t == c::Type::UInt(c::UInt::U32) =>
                    {
                        c::Value::UInt {
                            ty: c::UInt::U32,
                            value: n.parse::<u32>().map_err(|_| "invalid u32 literal")?.into(),
                        }
                    }
                    _ => return Err("scalar Core refuses constant".into()),
                };
                Ok((self.push(c::Operation::Literal(value), out), t))
            }
        }
    }
    fn rvalue(
        &mut self,
        r: &l::Rvalue,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        match r {
            l::Rvalue::Use(o, _) => {
                let (v, t) = self.operand(o, env, out)?;
                Ok((self.push(c::Operation::Copy(v), out), t))
            }
            l::Rvalue::UnaryOp(l::UnaryOp::Not, o) => {
                let (v, t) = self.operand(o, env, out)?;
                if t != c::Type::Bool {
                    return Err("not requires bool".into());
                }
                Ok((self.push(c::Operation::Not(v), out), t))
            }
            l::Rvalue::BinaryOp(op, a, b) => {
                let (a, at) = self.operand(a, env, out)?;
                let (b, bt) = self.operand(b, env, out)?;
                if at != bt {
                    return Err("LLBC scalar operand type mismatch".into());
                }
                let (op, t) = match op {
                    l::BinaryOp::Add(l::Overflow::Panic) | l::BinaryOp::Sub(l::Overflow::Panic)
                        if at == c::Type::UInt(c::UInt::U32) =>
                    {
                        (
                            c::Operation::Binary {
                                ty: c::UInt::U32,
                                op: if matches!(op, l::BinaryOp::Add(_)) {
                                    c::Arithmetic::Add
                                } else {
                                    c::Arithmetic::Sub
                                },
                                overflow: c::Overflow::Checked,
                                left: a,
                                right: b,
                            },
                            at,
                        )
                    }
                    l::BinaryOp::Eq | l::BinaryOp::Ne | l::BinaryOp::Lt | l::BinaryOp::Gt => {
                        let op = match op {
                            l::BinaryOp::Eq => c::Comparison::Equal,
                            l::BinaryOp::Ne => c::Comparison::NotEqual,
                            l::BinaryOp::Lt => c::Comparison::Less,
                            _ => c::Comparison::Greater,
                        };
                        if at == c::Type::Bool
                            && !matches!(op, c::Comparison::Equal | c::Comparison::NotEqual)
                        {
                            return Err("ordered bool comparison".into());
                        }
                        (
                            c::Operation::Compare {
                                ty: at,
                                op,
                                left: a,
                                right: b,
                            },
                            c::Type::Bool,
                        )
                    }
                    _ => return Err("scalar Core refuses binary operation".into()),
                };
                Ok((self.push(op, out), t))
            }
            _ => Err("scalar Core refuses rvalue".into()),
        }
    }
    fn child(&mut self, sequence: Vec<&l::Statement>, env: &Env) -> Result<c::Edge> {
        if self.blocks.len() >= 128 {
            return Err("scalar Core block budget exceeded".into());
        }
        let index = self.blocks.len();
        self.blocks.push(None);
        let mut inner = Env::new();
        let mut params = vec![];
        let mut arguments = vec![];
        for (&local, &(value, t)) in env {
            let p = self.fresh();
            inner.insert(local, (p, t));
            params.push((p, t));
            arguments.push(value);
        }
        self.path(sequence, inner, params, index)?;
        Ok(c::Edge {
            target: c::BlockId(index),
            arguments,
        })
    }
    fn path(
        &mut self,
        sequence: Vec<&l::Statement>,
        mut env: Env,
        parameters: Vec<(c::ValueId, c::Type)>,
        index: usize,
    ) -> Result<()> {
        let mut out = vec![];
        for (position, s) in sequence.iter().enumerate() {
            match &s.kind {
                l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => {
                    if !self.locals.contains_key(id) {
                        return Err("unknown storage local".into());
                    }
                    env.remove(id);
                }
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(place)) => {
                    let local = self.place(place)?;
                    if !env.contains_key(&local) {
                        return Err("uninitialized scalar fake read".into());
                    }
                }
                l::StatementKind::Assign(place, value) => {
                    let local = self.place(place)?;
                    let (v, t) = self.rvalue(value, &env, &mut out)?;
                    if self.locals[&local] != t {
                        return Err("LLBC scalar assignment type mismatch".into());
                    }
                    env.insert(local, (v, t));
                }
                l::StatementKind::Switch(switch) => {
                    let l::Scrutinee::Value(scrutinee) = &switch.data.scrutinee else {
                        return Err("scalar Core refuses discriminant switch".into());
                    };
                    let (condition, t) = self.operand(scrutinee, &env, &mut out)?;
                    if t != c::Type::Bool {
                        return Err("scalar Core requires Boolean switch".into());
                    }
                    let mut arms = [None, None];
                    let mut used = std::collections::BTreeSet::new();
                    for (tag, arm) in &switch.data.branches {
                        let l::ConstantKind::Bool(b) = tag.get().kind else {
                            return Err("scalar Core requires bool tags".into());
                        };
                        if ty(tag.get().ty.get())? != c::Type::Bool
                            || arms[usize::from(b)].replace(*arm).is_some()
                        {
                            return Err("duplicate/mistyped bool tag".into());
                        }
                    }
                    for arm in &mut arms {
                        if arm.is_none() {
                            *arm = switch.data.fallback;
                        }
                    }
                    let mut edges = vec![];
                    for arm in arms {
                        let arm = arm.ok_or("missing bool arm")?;
                        used.insert(arm);
                        let branch = switch.branches.get(arm).ok_or("unknown bool branch")?;
                        let next = branch
                            .statements
                            .iter()
                            .chain(sequence[position + 1..].iter().copied())
                            .collect();
                        edges.push(self.child(next, &env)?);
                    }
                    if used.len() != switch.branches.len() {
                        return Err("unselected LLBC branch".into());
                    }
                    let no = edges.remove(0);
                    let yes = edges.remove(0);
                    self.blocks[index] = Some(c::Block {
                        parameters,
                        instructions: out,
                        terminator: c::Terminator::Branch { condition, yes, no },
                    });
                    return Ok(());
                }
                l::StatementKind::Return => {
                    let result = env.get(&0).ok_or("uninitialized return local")?.0;
                    self.blocks[index] = Some(c::Block {
                        parameters,
                        instructions: out,
                        terminator: c::Terminator::Return(result),
                    });
                    return Ok(());
                }
                _ => return Err("scalar Core refuses statement/effect".into()),
            }
        }
        Err("scalar Core path has no return".into())
    }
}

// Validate the original structure too: CPS suffixes may be unreachable on one
// path, but unsupported effects must never disappear behind an early return.
fn scan(block: &l::Block) -> Result<()> {
    let mut returned = false;
    for statement in &block.statements {
        if returned
            && !matches!(
                statement.kind,
                l::StatementKind::StorageLive(_) | l::StatementKind::StorageDead(_)
            )
        {
            return Err("statement after LLBC return".into());
        }
        match &statement.kind {
            l::StatementKind::StorageLive(_)
            | l::StatementKind::StorageDead(_)
            | l::StatementKind::Borrowck(l::Borrowck::FakeRead(_)) => {}
            l::StatementKind::Assign(
                _,
                l::Rvalue::Use(_, _)
                | l::Rvalue::BinaryOp(
                    l::BinaryOp::Eq
                    | l::BinaryOp::Ne
                    | l::BinaryOp::Lt
                    | l::BinaryOp::Gt
                    | l::BinaryOp::Add(l::Overflow::Panic)
                    | l::BinaryOp::Sub(l::Overflow::Panic),
                    _,
                    _,
                )
                | l::Rvalue::UnaryOp(l::UnaryOp::Not, _),
            ) => {}
            l::StatementKind::Switch(switch) => {
                for branch in &switch.branches {
                    scan(branch)?;
                }
            }
            l::StatementKind::Return => returned = true,
            _ => return Err("scalar Core refuses statement/effect".into()),
        }
    }
    Ok(())
}
