use super::*;
use std::collections::VecDeque;

pub(super) struct Flow {
    pub(super) reads: Vec<Slot>,
    pub(super) writes: Vec<Slot>,
    pub(super) successors: Vec<usize>,
}

impl Draft {
    pub(in super::super) fn validate(self, pool: &BTreeMap<u32, Slot>) -> Result<Module> {
        let mut module = Module {
            functions: vec![],
            by_id: BTreeMap::new(),
            constants: pool.iter().map(|(&n, &s)| (s, n)).collect(),
        };
        if module.constants.len() != pool.len() || module.constants.contains_key(&LENGTH) {
            return Err("constant alias".into());
        }
        // The frontend emits callees before callers. Only previously
        // validated definitions are visible when checking a call site.
        for (sig, body) in self.functions {
            let id = sig.id;
            let mut labels = BTreeMap::new();
            for (i, op) in body.iter().enumerate() {
                if let Step::Label(label) = op
                    && labels.insert(*label, i).is_some()
                {
                    return Err("repeated label".into());
                }
            }
            let mut f = Function {
                sig,
                body,
                labels,
                flow: vec![],
                results: Default::default(),
            };
            f.flow = f
                .check(&module)
                .map_err(|e| format!("shared function {id}: {e}"))?;
            if module.by_id.insert(id, module.functions.len()).is_some() {
                return Err("duplicate function".into());
            }
            module.functions.push(f);
        }
        Ok(module)
    }
}
impl Function {
    fn check(&self, m: &Module) -> Result<Vec<Flow>> {
        let s = &self.sig;
        if !matches!(self.body.first(), Some(Step::Label(_))) || s.outputs.is_empty() {
            return Err("bad entry or result".into());
        }
        if s.types
            .keys()
            .any(|k| *k <= LENGTH || m.constants.contains_key(k))
            || s.args
                .iter()
                .chain(&s.outputs)
                .any(|k| !s.types.contains_key(k))
            || s.args.iter().collect::<BTreeSet<_>>().len() != s.args.len()
        {
            return Err("invalid locals or signature".into());
        }
        let local = |d: &Slot| s.types.get(d).copied().ok_or("unknown local");
        let ty = |x: &Slot| {
            if *x == LENGTH {
                Ok(c::Type::UInt(c::UInt::Usize))
            } else {
                local(x)
            }
        };
        let expect = |x: &Slot, t: c::Type| -> Result<()> {
            if let Some(&n) = m.constants.get(x) {
                if matches!(t, c::Type::Bool) && n > 1
                    || matches!(t, c::Type::UInt(c::UInt::U8)) && n > 255
                {
                    return Err("literal out of range".into());
                }
            } else if ty(x)? != t {
                return Err(format!("wrong type for {x}, want {t:?}").into());
            }
            Ok(())
        };
        let dest = |l: &usize| self.labels.get(l).copied().ok_or("unknown branch target");
        let mut flow = Vec::new();
        for (i, op) in self.body.iter().enumerate() {
            let mut edge = vec![i + 1];
            let mut reads = vec![];
            let mut writes = vec![];
            match op {
                Step::Label(_) => {}
                Step::Copy(d, x) => {
                    expect(x, local(d)?)?;
                    reads.push(*x);
                    writes.push(*d);
                }
                Step::Scalar { dst, kernel, args } => {
                    opcode(kernel)?;
                    let ir = kernel.ir();
                    if kernel.profile() != c::PointerWidth::Bits64
                        || args.len() != ir.parameters.len()
                        || ir.result != local(dst)?
                    {
                        return Err("kernel signature".into());
                    }
                    for (x, &t) in args.iter().zip(&ir.parameters) {
                        expect(x, t)?;
                    }
                    reads.extend(args);
                    writes.push(*dst);
                }
                Step::Read { dst, index, .. } => {
                    expect(index, c::Type::UInt(c::UInt::Usize))?;
                    if local(dst)? != c::Type::UInt(c::UInt::U8) {
                        return Err("byte result".into());
                    }
                    reads.push(*index);
                    writes.push(*dst);
                }
                Step::Call { callee, args, dst } => {
                    let callee =
                        &m.functions[*m.by_id.get(callee).ok_or("nonpreceding callee")?].sig;
                    if args.len() != callee.args.len() {
                        return Err("call arity".into());
                    }
                    for (x, p) in args.iter().zip(&callee.args) {
                        expect(x, callee.types[p])?;
                    }
                    reads.extend(args);
                    for (i, slot) in callee.outputs.iter().enumerate() {
                        let d = dst.checked_add(i).ok_or("result slot overflow")?;
                        if local(&d)? != callee.types[slot] {
                            return Err("call result".into());
                        }
                        writes.push(d);
                    }
                }
                Step::IfEqual(x, y, label) => {
                    let t = ty(x)
                        .or_else(|_| ty(y))
                        .unwrap_or(c::Type::UInt(c::UInt::U32));
                    expect(x, t)?;
                    expect(y, t)?;
                    reads.extend([*x, *y]);
                    edge.push(dest(label)?);
                }
                Step::Jump(l) => edge = vec![dest(l)?],
                Step::Return => {
                    reads.extend(&s.outputs);
                    edge.clear();
                }
                Step::Trap => edge.clear(),
            }
            if edge.contains(&self.body.len()) {
                return Err("function falls through".into());
            }
            reads.retain(|x| *x != LENGTH && !m.constants.contains_key(x));
            flow.push(Flow {
                reads,
                writes,
                successors: edge,
            });
        }
        // Must-initialization at reachable program points. Each later
        // incoming path can only remove facts, even around a back edge.
        let mut incoming = vec![None; flow.len()];
        incoming[0] = Some(s.args.iter().copied().collect::<BTreeSet<Slot>>());
        let mut queue = VecDeque::from([0]);
        while let Some(i) = queue.pop_front() {
            let mut initialized = incoming[i].clone().unwrap();
            let op = &flow[i];
            for x in &op.reads {
                if !initialized.contains(x) {
                    return Err(format!("uninitialized local {x} at step {i}").into());
                }
            }
            initialized.extend(&op.writes);
            for &next in &op.successors {
                if let Some(prev) = &mut incoming[next] {
                    let before = prev.len();
                    prev.retain(|x| initialized.contains(x));
                    if before == prev.len() {
                        continue;
                    }
                } else {
                    incoming[next] = Some(initialized.clone());
                }
                queue.push_back(next);
            }
        }
        Ok(flow)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Step::*;
    fn draft(body: Vec<Step>) -> Draft {
        let mut d = Draft::default();
        d.begin(Signature {
            id: 0,
            types: BTreeMap::from([
                (2, c::Type::Bool),
                (3, c::Type::Bool),
                (4, c::Type::UInt(c::UInt::U8)),
            ]),
            args: vec![2],
            outputs: vec![3],
        });
        d.body = body;
        d.end();
        d
    }
    fn error(body: Vec<Step>, why: &str) {
        let e = draft(body)
            .validate(&BTreeMap::new())
            .err()
            .expect("accepted invalid body");
        assert!(e.to_string().contains(why), "{e}");
    }
    #[test]
    fn check_all_paths_including_cold_edges() {
        error(vec![Label(1), Jump(8)], "unknown branch");
        error(vec![Label(1), Trap, Label(1), Trap], "repeated label");
        error(vec![Label(1), Trap, Copy(3, 4), Return], "wrong type");
        error(
            vec![
                Label(1),
                Read {
                    dst: 4,
                    index: 2,
                    table: false,
                },
                Trap,
            ],
            "wrong type",
        );
        error(vec![Label(1), Copy(3, 2)], "falls through");
    }
    #[test]
    fn joins_require_initialized_results() {
        error(
            vec![Label(1), IfEqual(2, 2, 3), Copy(3, 2), Label(3), Return],
            "uninitialized",
        );
        error(
            vec![
                Label(1),
                IfEqual(2, 2, 3),
                Jump(4),
                Label(3),
                Copy(3, 2),
                Label(4),
                Return,
            ],
            "uninitialized",
        );
        error(
            vec![
                Label(1),
                IfEqual(3, 2, 3),
                Copy(3, 2),
                Jump(1),
                Label(3),
                Return,
            ],
            "uninitialized",
        );
    }
    #[test]
    fn calls_need_preceding_typed_definitions() {
        error(
            vec![
                Label(1),
                Call {
                    callee: 0,
                    args: vec![2],
                    dst: 3,
                },
                Return,
            ],
            "nonpreceding",
        );
        for (args, dst) in [(vec![], 7), (vec![6], 8)] {
            let mut d = draft(vec![Label(1), Copy(3, 2), Return]);
            d.begin(Signature {
                id: 1,
                types: BTreeMap::from([
                    (6, c::Type::Bool),
                    (7, c::Type::Bool),
                    (8, c::Type::UInt(c::UInt::U8)),
                ]),
                args: vec![6],
                outputs: vec![7],
            });
            d.body = vec![
                Label(2),
                Call {
                    callee: 0,
                    args,
                    dst,
                },
                Trap,
            ];
            d.end();
            assert!(d.validate(&BTreeMap::new()).is_err());
        }
    }
    #[test]
    fn contextual_literals_must_fit() {
        let bad = draft(vec![Label(1), Copy(3, 9), Return]);
        assert!(bad.validate(&BTreeMap::from([(2, 9)])).is_err());
    }
    #[test]
    fn refuse_otherwise_valid_core_with_reversed_operands() {
        use c::{Type, ValueId as V};
        let t = Type::UInt(c::UInt::U32);
        let kernel = c::Function {
            parameters: vec![t, t],
            result: Type::Bool,
            blocks: vec![c::Block {
                parameters: vec![(V(0), t), (V(1), t)],
                instructions: vec![c::Instruction {
                    result: V(2),
                    operation: c::Operation::Compare {
                        op: c::Comparison::Less,
                        ty: t,
                        left: V(1),
                        right: V(0),
                    },
                }],
                terminator: c::Terminator::Return(V(2)),
            }],
        }
        .validate(c::PointerWidth::Bits64)
        .unwrap();
        assert!(Step::scalar(3, kernel, vec![5, 6]).is_err());
    }
}
