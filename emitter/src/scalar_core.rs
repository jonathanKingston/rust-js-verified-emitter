//! Fail-closed scalar and by-value record LLBC → typed Core IR.
mod arrays;
mod cfg;
pub(crate) mod storage;
use crate::llbc as l;
use core_ir as c;
use std::collections::BTreeMap;
type Result<T> = std::result::Result<T, String>;
type Env = BTreeMap<l::Id, (c::ValueId, c::Type)>;
fn unit_adt(adt: &l::Adt) -> bool {
    adt.builtin.as_deref() == Some("Tuple") && adt.generics.values().all(Vec::is_empty)
}
pub(crate) fn ty(t: &l::Type) -> Result<c::Type> {
    match t {
        l::Type::Adt(adt) if unit_adt(adt) => Ok(c::Type::Unit),
        l::Type::Scalar(l::Scalar::Bool) => Ok(c::Type::Bool),
        l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(w))) => {
            Ok(c::Type::UInt(unsigned(w)?))
        }
        _ => Err("scalar Core supports only u8/u32/usize/bool/unit".into()),
    }
}

fn unsigned(width: &str) -> Result<c::UInt> {
    match width {
        "U8" => Ok(c::UInt::U8),
        "U32" => Ok(c::UInt::U32),
        "Usize" => Ok(c::UInt::Usize),
        _ => Err("unsupported unsigned width".into()),
    }
}

#[derive(Default)]
pub(crate) struct RecordContext {
    pub array_plans: BTreeMap<l::Id, crate::llbc_array_plan::FunctionPlan>,
    pub storage_plans: BTreeMap<l::Id, crate::llbc_storage_plan::FunctionPlan>,
    // None retains the legacy selected-kernel admission, not a public usize ABI.
    pub shared_profile: Option<c::PointerWidth>,
    pub ids: BTreeMap<l::Id, c::RecordId>,
    pub layouts: Vec<c::RecordLayout>,
}
impl RecordContext {
    pub fn adt(&self, adt: &l::Adt) -> Result<c::RecordId> {
        if adt.builtin.is_some() || adt.generics.values().any(|v| !v.is_empty()) {
            return Err("record requires a nongeneric named type".into());
        }
        self.ids
            .get(&adt.id)
            .copied()
            .ok_or_else(|| "unknown LLBC record identity".into())
    }
    pub fn ty(&self, t: &l::Type) -> Result<c::Type> {
        if let l::Type::Adt(adt) = t
            && !unit_adt(adt)
        {
            return Ok(c::Type::Record(self.adt(adt)?));
        }
        if let l::Type::Ref(_, inner, access) = t {
            if self.storage_plans.is_empty() {
                return Err("source references require checked storage plan".into());
            }
            let c::Type::Record(record) = self.ty(inner.get())? else {
                return Err("record reference requires record pointee".into());
            };
            return Ok(c::Type::RecordRef {
                record,
                access: match access {
                    l::Mutability::Shared => c::RecordAccess::ReadOnly,
                    l::Mutability::Mut => c::RecordAccess::ReadWrite,
                },
            });
        }
        let ty = ty(t)?;
        if self.shared_profile.is_none()
            && matches!(ty, c::Type::UInt(c::UInt::U8 | c::UInt::Usize))
        {
            return Err("legacy scalar Core supports only u32/bool/unit".into());
        }
        Ok(ty)
    }
    fn constant(&self, value: &l::Constant) -> Result<c::Value> {
        let ty = self.ty(value.ty.get())?;
        match &value.kind {
            l::ConstantKind::Bool(b) if ty == c::Type::Bool => Ok(c::Value::Bool(*b)),
            l::ConstantKind::Integer(l::IntegerConstant::Unsigned(width, text)) => {
                let kind = unsigned(width)?;
                if ty != c::Type::UInt(kind)
                    || text.is_empty()
                    || !text.bytes().all(|c| c.is_ascii_digit())
                {
                    return Err("mistyped or malformed unsigned literal".into());
                }
                let value = text
                    .parse::<u64>()
                    .map_err(|_| "invalid unsigned literal")?;
                let max = match (kind, self.shared_profile) {
                    (c::UInt::U8, _) => u8::MAX.into(),
                    (c::UInt::U32, _) | (c::UInt::Usize, Some(c::PointerWidth::Bits32)) => {
                        u32::MAX.into()
                    }
                    (c::UInt::Usize, Some(c::PointerWidth::Bits64)) => u64::MAX,
                    _ => return Err("usize requires an explicit shared profile".into()),
                };
                if value > max {
                    return Err("unsigned literal exceeds source width".into());
                }
                Ok(c::Value::UInt { ty: kind, value })
            }
            _ => Err("scalar Core refuses constant".into()),
        }
    }
}

// Cleanup-free scalar calls propagate the original panic. Do not discard
// observable unwind effects or treat an arbitrary cleanup body as a resume.
pub(crate) fn direct_call(call: &l::CallStatement) -> Result<l::Id> {
    let l::Function::Regular(reference) = &call.call.func;
    if reference.generics.values().any(|v| !v.is_empty()) {
        return Err("scalar Core refuses generic calls".into());
    }
    let Some((last, prefix)) = call.on_unwind.statements.split_last() else {
        return Err("scalar call requires explicit unwind resume".into());
    };
    if !matches!(last.kind, l::StatementKind::UnwindResume)
        || prefix
            .iter()
            .any(|s| !matches!(s.kind, l::StatementKind::StorageDead(_)))
    {
        return Err("scalar Core refuses call unwind effects".into());
    }
    let l::FunctionKind::Fun(id) = reference.kind;
    Ok(id)
}

pub fn lower(decl: &l::Declaration) -> Result<c::ValidatedFunction> {
    lower_raw(decl, &BTreeMap::new(), &RecordContext::default())?
        .validate(c::PointerWidth::Bits64)
        .map_err(|e| format!("Core validation: {e}"))
}

pub(crate) fn lower_raw(
    decl: &l::Declaration,
    calls: &BTreeMap<l::Id, (c::FunctionId, c::Type)>,
    records: &RecordContext,
) -> Result<c::Function> {
    let storage_plan = records.storage_plans.get(&decl.def_id);
    let array_plan = records.array_plans.get(&decl.def_id);
    if storage_plan.is_some() && array_plan.is_some() {
        return Err("mixed array and record storage function refused".into());
    }
    if storage_plan.is_none() && decl.generics.values().any(|v| !v.is_empty()) {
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
        if array_plan.is_some_and(|p| p.ephemeral.contains(&local.index)) {
            continue;
        }
        let ty = if let Some(shape) = array_plan.and_then(|p| p.arrays.get(&local.index)) {
            shape.core()
        } else {
            records.ty(local.ty.get())?
        };
        if locals.insert(local.index, ty).is_some() {
            return Err("duplicate LLBC local".into());
        }
    }
    let inputs: Vec<_> = signature
        .inputs
        .iter()
        .map(|t| records.ty(t.get()))
        .collect::<Result<_>>()?;
    let output = records.ty(signature.output.get())?;
    if body.locals.arg_count != inputs.len() || locals.get(&0) != Some(&output) {
        return Err("LLBC scalar signature/locals mismatch".into());
    }
    if storage_plan.is_none() {
        if array_plan.is_some() {
            scan_with_arrays(&body.body, array_plan)?;
        } else {
            scan(&body.body)?;
        }
    }
    let mut lower = Lower {
        array_state: array_plan.map(arrays::State::new),
        storage_plan,
        locals,
        next: 0,
        blocks: vec![],
        calls,
        records,
    };
    // Admission sees every original rvalue before CFG reachability filtering.
    // This synthetic environment is discarded: real initializedness and state
    // are still checked by the ordinary lowering below.
    if storage_plan.is_none() {
        lower.preflight(&body.body)?;
    }
    lower.next = 0;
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
    if cfg::contains_loop(&body.body) {
        cfg::lower(&mut lower, &body.body, env, params)?;
    } else {
        lower.path(body.body.statements.iter().collect(), env, params, 0)?;
    }
    let f = c::Function {
        parameters: inputs,
        result: output,
        blocks: lower
            .blocks
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or("unfinished scalar blocks")?,
    };
    Ok(f)
}
struct Lower<'a> {
    array_state: Option<arrays::State<'a>>,
    storage_plan: Option<&'a crate::llbc_storage_plan::FunctionPlan>,
    records: &'a RecordContext,
    calls: &'a BTreeMap<l::Id, (c::FunctionId, c::Type)>,
    locals: BTreeMap<l::Id, c::Type>,
    next: usize,
    blocks: Vec<Option<c::Block>>,
}
struct DispatchState {
    index: usize,
    env: Env,
    parameters: Vec<(c::ValueId, c::Type)>,
    instructions: Vec<c::Instruction>,
    subject: c::ValueId,
}
impl Lower<'_> {
    fn preflight(&mut self, block: &l::Block) -> Result<()> {
        let environment: Env = self
            .locals
            .iter()
            .map(|(&id, &ty)| (id, (c::ValueId(id), ty)))
            .collect();
        for statement in &block.statements {
            if self
                .array_state
                .as_ref()
                .is_some_and(|s| s.plan.owns_statement(statement))
            {
                continue;
            }
            match &statement.kind {
                l::StatementKind::Assign(place, rvalue) => {
                    let expected = self.locate(place)?.2;
                    let (_, actual) = self.rvalue(rvalue, &environment, &mut vec![])?;
                    if expected != actual {
                        return Err("LLBC assignment/destination type mismatch".into());
                    }
                }
                l::StatementKind::Switch(switch) => {
                    if let l::Scrutinee::Value(operand) = &switch.data.scrutinee {
                        let (_, ty) = self.operand(operand, &environment, &mut vec![])?;
                        if !matches!(ty, c::Type::Bool | c::Type::UInt(c::UInt::U32)) {
                            return Err("scalar Core requires Boolean/u32 switch".into());
                        }
                    }
                    for branch in &switch.branches {
                        self.preflight(branch)?;
                    }
                }
                l::StatementKind::Loop(body) => self.preflight(body)?,
                _ => {}
            }
        }
        Ok(())
    }
    fn fresh(&mut self) -> c::ValueId {
        let v = c::ValueId(self.next);
        self.next += 1;
        v
    }
    fn locate(&self, p: &l::Place) -> Result<(l::Id, Vec<usize>, c::Type)> {
        let expected = self.records.ty(p.ty.get())?;
        match &p.kind {
            l::PlaceKind::Local(id) => {
                if self.locals.get(id) != Some(&expected) {
                    return Err("LLBC place type mismatch".into());
                }
                Ok((*id, vec![], expected))
            }
            l::PlaceKind::Projection(base, l::Projection::Field(None, index)) => {
                let (root, mut path, ty) = self.locate(base)?;
                let c::Type::Record(record) = ty else {
                    return Err("field requires a record".into());
                };
                let field = self.records.layouts[record.0]
                    .fields
                    .get(*index)
                    .ok_or("unknown LLBC field")?;
                if field.ty != expected {
                    return Err("LLBC projected field type mismatch".into());
                }
                path.push(*index);
                Ok((root, path, expected))
            }
            _ => Err("record frontend refuses references or unsupported projections".into()),
        }
    }
    fn read_place(
        &mut self,
        p: &l::Place,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        if let Some(value) = self.storage_read(p, env, out)? {
            return Ok(value);
        }
        let (root, path, ty) = self.locate(p)?;
        let mut value = env.get(&root).ok_or("uninitialized record/scalar local")?.0;
        for field in path {
            value = self.push(
                c::Operation::RecordField {
                    record: value,
                    field,
                },
                out,
            );
        }
        Ok((value, ty))
    }
    fn write_place(
        &mut self,
        p: &l::Place,
        value: c::ValueId,
        ty: c::Type,
        env: &mut Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<()> {
        if self.storage_write(p, value, ty, env, out)? {
            return Ok(());
        }
        let (root, path, expected) = self.locate(p)?;
        if ty != expected {
            return Err("LLBC assignment/destination type mismatch".into());
        }
        if path.is_empty() {
            env.insert(root, (value, ty));
            return Ok(());
        }
        let mut current = env
            .get(&root)
            .ok_or("partial record initialization requires storage lowering")?
            .0;
        let mut parents = vec![];
        for (position, &field) in path.iter().enumerate() {
            parents.push((current, field));
            if position + 1 < path.len() {
                current = self.push(
                    c::Operation::RecordField {
                        record: current,
                        field,
                    },
                    out,
                );
            }
        }
        let mut replacement = value;
        for (record, field) in parents.into_iter().rev() {
            replacement = self.push(
                c::Operation::RecordUpdate {
                    record,
                    field,
                    value: replacement,
                },
                out,
            );
        }
        env.insert(root, (replacement, self.locals[&root]));
        Ok(())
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
                if matches!(o, l::Operand::Copy(..))
                    && matches!(self.records.ty(p.ty.get())?, c::Type::Record(_))
                {
                    return Err("copies of records are outside the admitted source subset".into());
                }
                self.read_place(p, env, out)
            }
            l::Operand::Const(v) => {
                let v = v.get();
                let t = self.records.ty(v.ty.get())?;
                let value = self.records.constant(v)?;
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
            l::Rvalue::Ref(borrow) if self.storage_plan.is_some() => {
                self.storage_borrow(borrow, env, out)
            }
            l::Rvalue::Aggregate(l::Aggregate::Adt(adt, None, None), values)
                if unit_adt(adt) && values.is_empty() =>
            {
                Ok((
                    self.push(c::Operation::Literal(c::Value::Unit), out),
                    c::Type::Unit,
                ))
            }
            l::Rvalue::Aggregate(l::Aggregate::Adt(adt, None, None), values) => {
                let record = self.records.adt(adt)?;
                let fields = values
                    .iter()
                    .map(|o| self.operand(o, env, out).map(|v| v.0))
                    .collect::<Result<Vec<_>>>()?;
                Ok((
                    self.push(c::Operation::Record { record, fields }, out),
                    c::Type::Record(record),
                ))
            }
            l::Rvalue::Use(o, _) => {
                let (v, t) = self.operand(o, env, out)?;
                Ok((self.push(c::Operation::Copy(v), out), t))
            }
            l::Rvalue::UnaryOp(l::UnaryOp::Cast(target), o)
                if self.records.shared_profile.is_some() =>
            {
                let (value, source) = self.operand(o, env, out)?;
                let c::Type::UInt(target) = self.records.ty(target)? else {
                    return Err("unsigned cast requires an unsigned target".into());
                };
                if !matches!(source, c::Type::UInt(_)) {
                    return Err("unsigned cast requires an unsigned source".into());
                }
                Ok((
                    self.push(c::Operation::Cast { value, target }, out),
                    c::Type::UInt(target),
                ))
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
                    l::BinaryOp::Eq
                    | l::BinaryOp::Ne
                    | l::BinaryOp::Lt
                    | l::BinaryOp::Gt
                    | l::BinaryOp::Le
                    | l::BinaryOp::Ge => {
                        if self.records.shared_profile.is_none()
                            && matches!(op, l::BinaryOp::Le | l::BinaryOp::Ge)
                        {
                            return Err("legacy scalar Core refuses comparison".into());
                        }
                        let op = match op {
                            l::BinaryOp::Eq => c::Comparison::Equal,
                            l::BinaryOp::Ne => c::Comparison::NotEqual,
                            l::BinaryOp::Lt => c::Comparison::Less,
                            l::BinaryOp::Le => c::Comparison::LessEqual,
                            l::BinaryOp::Ge => c::Comparison::GreaterEqual,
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
    // Reserve all tests before their targets so every Core edge stays forward.
    // A grouped arm is compiled once; each test transfers the current environment.
    fn u32_switch(
        &mut self,
        switch: &l::Switch,
        suffix: &[&l::Statement],
        first: DispatchState,
    ) -> Result<()> {
        let unsigned = c::Type::UInt(c::UInt::U32);
        let fallback = switch.data.fallback.ok_or("u32 switch requires fallback")?;
        let mut used = std::collections::BTreeSet::from([fallback]);
        let mut tags = std::collections::BTreeSet::new();
        let mut cases = vec![];
        for (tag, arm) in &switch.data.branches {
            let l::ConstantKind::Integer(l::IntegerConstant::Unsigned(width, text)) =
                &tag.get().kind
            else {
                return Err("u32 switch requires unsigned tags".into());
            };
            if width != "U32" || ty(tag.get().ty.get())? != unsigned {
                return Err("mistyped u32 switch tag".into());
            }
            let value = text.parse::<u32>().map_err(|_| "invalid u32 switch tag")?;
            if !tags.insert(value) {
                return Err("duplicate u32 switch tag".into());
            }
            used.insert(*arm);
            cases.push((value, *arm));
        }
        if used.iter().any(|i| *i >= switch.branches.len()) || used.len() != switch.branches.len() {
            return Err("unknown or unselected u32 switch branch".into());
        }
        let initial_env = first.env.clone();
        let mut tests = vec![first];
        for _ in 1..cases.len() {
            if self.blocks.len() >= 128 {
                return Err("scalar Core block budget exceeded".into());
            }
            let index = self.blocks.len();
            self.blocks.push(None);
            let mut env = Env::new();
            let mut parameters = vec![];
            for (&local, &(_, ty)) in &initial_env {
                let value = self.fresh();
                env.insert(local, (value, ty));
                parameters.push((value, ty));
            }
            let subject = self.fresh();
            parameters.push((subject, unsigned));
            tests.push(DispatchState {
                index,
                env,
                parameters,
                instructions: vec![],
                subject,
            });
        }
        let mut arms = vec![];
        for branch in &switch.branches {
            let sequence = branch
                .statements
                .iter()
                .chain(suffix.iter().copied())
                .collect();
            arms.push(self.child(sequence, &initial_env)?.target);
        }
        let indices: Vec<_> = tests.iter().map(|t| c::BlockId(t.index)).collect();
        for (i, mut test) in tests.into_iter().enumerate() {
            let arguments: Vec<_> = test.env.values().map(|v| v.0).collect();
            let target = |arm: usize| c::Edge {
                target: arms[arm],
                arguments: arguments.clone(),
            };
            let terminator = if let Some(&(tag, arm)) = cases.get(i) {
                let literal = self.push(
                    c::Operation::Literal(c::Value::UInt {
                        ty: c::UInt::U32,
                        value: tag.into(),
                    }),
                    &mut test.instructions,
                );
                let condition = self.push(
                    c::Operation::Compare {
                        ty: unsigned,
                        op: c::Comparison::Equal,
                        left: test.subject,
                        right: literal,
                    },
                    &mut test.instructions,
                );
                let no = if let Some(&next) = indices.get(i + 1) {
                    let mut arguments = arguments.clone();
                    arguments.push(test.subject);
                    c::Edge {
                        target: next,
                        arguments,
                    }
                } else {
                    target(fallback)
                };
                c::Terminator::Branch {
                    condition,
                    yes: target(arm),
                    no,
                }
            } else {
                c::Terminator::Jump(target(fallback))
            };
            self.blocks[test.index] = Some(c::Block {
                parameters: test.parameters,
                instructions: test.instructions,
                terminator,
            });
        }
        Ok(())
    }
    fn effect(
        &mut self,
        s: &l::Statement,
        env: &mut Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<()> {
        if self.array_effect(s, env, out)? {
            return Ok(());
        }
        match &s.kind {
            l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => {
                if !self.locals.contains_key(id) {
                    return Err("unknown storage local".into());
                }
                env.remove(id);
            }
            l::StatementKind::Borrowck(l::Borrowck::FakeRead(place)) => {
                if !self.storage_fake_read(place, env)? {
                    self.read_place(place, env, out)?;
                }
            }
            l::StatementKind::Assign(place, value) => {
                let (v, t) = self.rvalue(value, env, out)?;
                self.write_place(place, v, t, env, out)?;
            }
            l::StatementKind::Call(call) => {
                let source = if self.storage_plan.is_some() {
                    storage::discover_call(call)?
                } else {
                    direct_call(call)?
                };
                for statement in &call.on_unwind.statements {
                    if let l::StatementKind::StorageDead(id) = statement.kind
                        && !self.locals.contains_key(&id)
                    {
                        return Err("unknown unwind storage local".into());
                    }
                }
                let &(function, result) = self
                    .calls
                    .get(&source)
                    .ok_or("scalar call requires a closed compilation unit")?;
                if self.locate(&call.dest)?.2 != result {
                    return Err("LLBC call destination/result mismatch".into());
                }
                let arguments = call
                    .call
                    .args
                    .iter()
                    .map(|argument| self.operand(argument, env, out).map(|v| v.0))
                    .collect::<Result<Vec<_>>>()?;
                let value = self.push(
                    c::Operation::Call {
                        function,
                        arguments,
                    },
                    out,
                );
                self.write_place(&call.dest, value, result, env, out)?;
                if self.storage_plan.is_some() {
                    for argument in &call.call.args {
                        if let l::Operand::Move(p) = argument
                            && matches!(self.records.ty(p.ty.get())?, c::Type::RecordRef { .. })
                        {
                            let l::PlaceKind::Local(id) = p.kind else {
                                return Err("reference move requires local".into());
                            };
                            env.remove(&id);
                        }
                    }
                }
            }
            _ => return Err("not a scalar effect".into()),
        }
        Ok(())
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
                l::StatementKind::StorageLive(_)
                | l::StatementKind::StorageDead(_)
                | l::StatementKind::Borrowck(_)
                | l::StatementKind::Assign(..)
                | l::StatementKind::Call(_) => self.effect(s, &mut env, &mut out)?,
                l::StatementKind::Switch(switch) => {
                    let l::Scrutinee::Value(scrutinee) = &switch.data.scrutinee else {
                        return Err("scalar Core refuses discriminant switch".into());
                    };
                    let (condition, t) = self.operand(scrutinee, &env, &mut out)?;
                    if t == c::Type::UInt(c::UInt::U32) {
                        return self.u32_switch(
                            switch,
                            &sequence[position + 1..],
                            DispatchState {
                                index,
                                env,
                                parameters,
                                instructions: out,
                                subject: condition,
                            },
                        );
                    }
                    if t != c::Type::Bool {
                        return Err("scalar Core requires Boolean/u32 switch".into());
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
pub(crate) fn scan(block: &l::Block) -> Result<()> {
    scan_at(block, 0, None)
}
fn scan_with_arrays(
    block: &l::Block,
    plan: Option<&crate::llbc_array_plan::FunctionPlan>,
) -> Result<()> {
    scan_at(block, 0, plan)
}
fn scan_at(
    block: &l::Block,
    depth: usize,
    array_plan: Option<&crate::llbc_array_plan::FunctionPlan>,
) -> Result<()> {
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
        if array_plan.is_some_and(|p| p.owns_statement(statement)) {
            continue;
        }
        match &statement.kind {
            l::StatementKind::StorageLive(_)
            | l::StatementKind::StorageDead(_)
            | l::StatementKind::Borrowck(l::Borrowck::FakeRead(_)) => {}
            l::StatementKind::Assign(
                _,
                l::Rvalue::Aggregate(l::Aggregate::Adt(adt, None, None), values),
            ) if unit_adt(adt) && values.is_empty() => {}
            l::StatementKind::Assign(
                _,
                l::Rvalue::Aggregate(l::Aggregate::Adt(_, None, None), _),
            ) => {}
            l::StatementKind::Assign(
                _,
                l::Rvalue::Use(_, _)
                | l::Rvalue::BinaryOp(
                    l::BinaryOp::Eq
                    | l::BinaryOp::Ne
                    | l::BinaryOp::Lt
                    | l::BinaryOp::Gt
                    | l::BinaryOp::Le
                    | l::BinaryOp::Ge
                    | l::BinaryOp::Add(l::Overflow::Panic)
                    | l::BinaryOp::Sub(l::Overflow::Panic),
                    _,
                    _,
                )
                | l::Rvalue::UnaryOp(l::UnaryOp::Not | l::UnaryOp::Cast(_), _),
            ) => {}
            l::StatementKind::Switch(switch) => {
                for branch in &switch.branches {
                    scan_at(branch, depth, array_plan)?;
                }
            }
            l::StatementKind::Call(call) => {
                direct_call(call)?;
            }
            l::StatementKind::Loop(body) => scan_at(body, depth + 1, array_plan)?,
            l::StatementKind::Break(level) | l::StatementKind::Continue(level) => {
                if *level >= depth {
                    return Err("loop jump has no target".into());
                }
                returned = true;
            }
            l::StatementKind::Return => returned = true,
            _ => return Err("scalar Core refuses statement/effect".into()),
        }
    }
    Ok(())
}

#[cfg(test)]
mod dispatch_tests {
    use super::*;
    fn uint() -> l::Untagged<l::Type> {
        l::Untagged::Untagged(l::Type::Scalar(l::Scalar::Integer(
            l::IntegerType::Unsigned("U32".into()),
        )))
    }
    fn tag(n: &str) -> l::Untagged<l::Constant> {
        l::Untagged::Untagged(l::Constant {
            ty: uint(),
            kind: l::ConstantKind::Integer(l::IntegerConstant::Unsigned("U32".into(), n.into())),
        })
    }
    fn arm(n: &str) -> l::Block {
        l::Block {
            statements: vec![
                l::Statement {
                    kind: l::StatementKind::Assign(
                        l::Place {
                            kind: l::PlaceKind::Local(0),
                            ty: uint(),
                        },
                        l::Rvalue::Use(l::Operand::Const(tag(n)), serde::de::IgnoredAny),
                    ),
                },
                l::Statement {
                    kind: l::StatementKind::Return,
                },
            ],
        }
    }
    fn switch() -> l::Switch {
        l::Switch {
            data: l::SwitchData {
                scrutinee: l::Scrutinee::Value(l::Operand::Move(l::Place {
                    kind: l::PlaceKind::Local(1),
                    ty: uint(),
                })),
                branches: vec![(tag("0"), 0), (tag("7"), 0), (tag("4294967295"), 1)],
                fallback: Some(2),
            },
            branches: vec![arm("10"), arm("20"), arm("30")],
        }
    }
    fn compile(switch: &l::Switch, checked: bool) -> Result<c::ValidatedFunction> {
        let t = c::Type::UInt(c::UInt::U32);
        let p = c::ValueId(0);
        let env = BTreeMap::from([(1, (p, t))]);
        let mut lower = Lower {
            array_state: None,
            storage_plan: None,
            calls: &BTreeMap::new(),
            records: &RecordContext::default(),
            locals: BTreeMap::from([(0, t), (1, t)]),
            next: 1,
            blocks: vec![None],
        };
        let mut instructions = vec![];
        let subject = if checked {
            let one = lower.push(
                c::Operation::Literal(c::Value::UInt {
                    ty: c::UInt::U32,
                    value: 1,
                }),
                &mut instructions,
            );
            lower.push(
                c::Operation::Binary {
                    ty: c::UInt::U32,
                    op: c::Arithmetic::Add,
                    overflow: c::Overflow::Checked,
                    left: p,
                    right: one,
                },
                &mut instructions,
            )
        } else {
            p
        };
        lower.u32_switch(
            switch,
            &[],
            DispatchState {
                index: 0,
                env,
                parameters: vec![(p, t)],
                instructions,
                subject,
            },
        )?;
        c::Function {
            parameters: vec![t],
            result: t,
            blocks: lower
                .blocks
                .into_iter()
                .collect::<Option<Vec<_>>>()
                .ok_or("unfinished tests")?,
        }
        .validate(c::PointerWidth::Bits64)
        .map_err(|e| format!("{e}"))
    }
    fn value(n: u32) -> c::Value {
        c::Value::UInt {
            ty: c::UInt::U32,
            value: n.into(),
        }
    }
    #[test]
    fn grouped_tags_share_arms_and_full_width_values_dispatch_correctly() {
        let f = compile(&switch(), false).unwrap();
        for (input, expected) in [(0, 10), (7, 10), (1, 30), (0x80000000, 30), (u32::MAX, 20)] {
            assert_eq!(f.execute(&[value(input)]), Ok(value(expected)));
        }
        let returns = f
            .ir()
            .blocks
            .iter()
            .filter(|b| matches!(b.terminator, c::Terminator::Return(_)))
            .count();
        assert_eq!(returns, 3, "grouped literals must share one compiled arm");
        let targets: Vec<_> = f
            .ir()
            .blocks
            .iter()
            .filter_map(|b| match &b.terminator {
                c::Terminator::Branch { yes, .. } => Some(yes.target),
                _ => None,
            })
            .collect();
        assert_eq!(targets[0], targets[1]);
    }
    #[test]
    fn checked_subject_executes_once_before_any_dispatch() {
        let f = compile(&switch(), true).unwrap();
        for (input, expected) in [(0, 30), (6, 10), (u32::MAX - 1, 20)] {
            assert_eq!(f.execute(&[value(input)]), Ok(value(expected)));
        }
        assert_eq!(
            f.execute(&[value(u32::MAX)]),
            Err(c::ExecutionError::Trap(c::Trap::Overflow))
        );
        let additions = f
            .ir()
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|i| matches!(i.operation, c::Operation::Binary { .. }))
            .count();
        assert_eq!(additions, 1);
    }
    #[test]
    fn malformed_literal_dispatch_refuses() {
        for mutation in 0..10 {
            let mut s = switch();
            match mutation {
                0 => s.data.fallback = None,
                1 => s.data.fallback = Some(99),
                2 => s.data.branches[0].1 = 99,
                3 => s.data.branches.push((tag("7"), 1)),
                4 => s.data.branches[0].0 = tag("4294967296"),
                5 => s.data.branches[0].0 = tag("-1"),
                6 => s.branches.push(arm("99")),
                7 => {
                    let l::Untagged::Untagged(tag) = &mut s.data.branches[0].0;
                    tag.kind = l::ConstantKind::Integer(l::IntegerConstant::Unsigned(
                        "U8".into(),
                        "0".into(),
                    ));
                }
                8 => {
                    let l::Untagged::Untagged(tag) = &mut s.data.branches[0].0;
                    tag.ty = l::Untagged::Untagged(l::Type::Scalar(l::Scalar::Bool));
                }
                _ => {
                    let l::Untagged::Untagged(tag) = &mut s.data.branches[0].0;
                    tag.kind = l::ConstantKind::Bool(false);
                }
            }
            assert!(compile(&s, false).is_err(), "mutation {mutation} admitted");
        }
    }
}
