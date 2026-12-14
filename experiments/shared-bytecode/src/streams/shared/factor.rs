//! Fold checked addition chains on the validated graph, before all
//! backends. No multiplication syntax or extension to the LLBC reader.
use super::*;
use c::Arithmetic::{Add, Mul};
const U32: c::Type = c::Type::UInt(c::UInt::U32);

fn binary(dst: Slot, op: c::Arithmetic, x: Slot, y: Slot) -> Result<Step> {
    let result = c::ValueId(2);
    let kernel = c::Function {
        parameters: vec![U32, U32],
        result: U32,
        blocks: vec![c::Block {
            parameters: vec![(c::ValueId(0), U32), (c::ValueId(1), U32)],
            instructions: vec![c::Instruction {
                result,
                operation: c::Operation::Binary {
                    ty: c::UInt::U32,
                    op,
                    overflow: c::Overflow::Checked,
                    left: c::ValueId(0),
                    right: c::ValueId(1),
                },
            }],
            terminator: c::Terminator::Return(result),
        }],
    }
    .validate(c::PointerWidth::Bits64)?;
    Step::scalar(dst, kernel, vec![x, y])
}

// opcode() and the module validator have checked the kernel convention,
// operand types, argument count and checked overflow policy.
fn arithmetic(step: &Step, want: c::Arithmetic) -> Option<(Slot, Slot, Slot)> {
    let Step::Scalar { dst, kernel, args } = step else {
        return None;
    };
    match kernel.ir().blocks[0].instructions[0].operation {
        c::Operation::Binary { op, .. } if op == want => Some((*dst, args[0], args[1])),
        _ => None,
    }
}

#[derive(Debug)]
struct Chain {
    end: usize,
    dst: Slot,
    base: Slot,
    factor: u16,
    adds: usize,
}

fn chain(body: &[Step], after: &[BTreeSet<Slot>], start: usize) -> Option<Chain> {
    let base = match &body[start] {
        Step::Copy(_, x) => *x,
        op => arithmetic(op, Add)?.1,
    };
    let mut terms = BTreeMap::from([(base, 1u16)]);
    let mut writes = BTreeSet::new();
    let mut peak = 1;
    let mut adds = 0;
    let mut best = None;
    for (i, op) in body.iter().enumerate().skip(start).take(32) {
        let (dst, factor) = if let Step::Copy(d, x) = op {
            let Some(&n) = terms.get(x) else { break };
            (*d, n)
        } else if let Some((d, x, y)) = arithmetic(op, Add) {
            let (Some(&a), Some(&b)) = (terms.get(&x), terms.get(&y)) else {
                break;
            };
            let Some(n) = a.checked_add(b) else { break };
            adds += 1;
            (d, n)
        } else {
            // Includes labels, backedges, calls and every other kind of trap.
            break;
        };
        terms.insert(dst, factor);
        writes.insert(dst);
        peak = peak.max(factor);
        // All terms denote nonnegative multiples of the entry value.
        // Earlier checks succeed whenever the final multiply succeeds
        // only if no earlier (even dead) multiple was larger.
        if adds >= 2 && factor == peak && writes.iter().all(|x| *x == dst || !after[i].contains(x))
        {
            best = Some(Chain {
                end: i,
                dst,
                base,
                factor,
                adds,
            });
        }
    }
    best
}

#[derive(Default, Debug)]
struct Stats {
    chains: usize,
    additions: usize,
    expanded: usize,
    removed: usize,
}

fn fold(f: &mut Function, p: &mut Program, stats: &mut Stats) -> Result<()> {
    let live = reuse::live_after(f, false);
    let mut next = 0;
    let mut plans = BTreeMap::new();
    while next < f.body.len() {
        if let Some(c) = chain(&f.body, &live, next) {
            let end = c.end;
            plans.insert(next, c);
            next = end + 1;
        } else {
            next += 1;
        }
    }
    let mut skip = 0;
    for (i, op) in std::mem::take(&mut f.body).into_iter().enumerate() {
        if i < skip {
            continue;
        }
        if let Some(c) = plans.get(&i) {
            let k = p.constant(u32::from(c.factor));
            f.body.push(binary(c.dst, Mul, c.base, k)?);
            skip = c.end + 1;
            stats.additions += c.adds;
            stats.chains += 1;
        } else {
            f.body.push(op);
        }
    }
    Ok(())
}

// A whole leaf must be just x*k or x*k+y. Capture argument indices,
// never the callee's local slot identities, except for the shared literal.
#[derive(Debug)]
struct Leaf {
    input: usize,
    factor: Slot,
    extra: Option<usize>,
}
impl Leaf {
    fn recognize(f: &Function, constants: &BTreeMap<Slot, u32>) -> Option<Self> {
        let [output] = f.sig.outputs[..] else {
            return None;
        };
        let [Step::Label(_), product, rest @ .., Step::Return] = &f.body[..] else {
            return None;
        };
        let (temp, x, factor) = arithmetic(product, Mul)?;
        let parameter = |s| f.sig.args.iter().position(|&arg| arg == s);
        let input = parameter(x)?;
        constants.get(&factor)?;
        let extra = match rest {
            [] if temp == output => None,
            [sum] => {
                let (d, a, b) = arithmetic(sum, Add)?;
                if d != output || a != temp || b == temp {
                    return None;
                }
                Some(parameter(b)?)
            }
            _ => return None,
        };
        Some(Self {
            input,
            factor,
            extra,
        })
    }

    fn replace(&self, dst: Slot, args: &[Slot], body: &mut Vec<Step>) -> Result<bool> {
        let y = self.extra.map(|i| args[i]);
        // A call snapshots all inputs. The multiply can overwrite the
        // original x, but the original y must survive until the addition.
        if y == Some(dst) {
            return Ok(false);
        }
        body.push(binary(dst, Mul, args[self.input], self.factor)?);
        if let Some(y) = y {
            body.push(binary(dst, Add, dst, y)?);
        }
        Ok(true)
    }
}

impl Module {
    pub(in super::super) fn factor(self, p: &mut Program, expand: bool) -> Result<Self> {
        let mut stats = Stats::default();
        let mut draft = Draft::default();
        for mut f in self.functions {
            fold(&mut f, p, &mut stats)?;
            draft.functions.push((f.sig, f.body));
        }
        let mut m = draft.validate(&p.pool)?;
        if expand {
            m = m.expand(p, &mut stats)?;
        }
        eprintln!("checked factors: {stats:?}");
        Ok(m)
    }

    fn expand(self, p: &mut Program, stats: &mut Stats) -> Result<Self> {
        let leaves: BTreeMap<_, _> = self
            .functions
            .iter()
            .filter_map(|f| Leaf::recognize(f, &self.constants).map(|l| (f.sig.id, l)))
            .collect();
        let mut keep: BTreeSet<_> = p.exports.iter().map(|(_, f)| self.entry(f)).collect();
        let mut draft = Draft::default();
        for f in self.functions {
            let mut body = Vec::new();
            for op in f.body {
                if let Step::Call {
                    callee,
                    dst,
                    ref args,
                } = op
                {
                    if let Some(leaf) = leaves.get(&callee)
                        && leaf.replace(dst, args, &mut body)?
                    {
                        stats.expanded += 1;
                        continue;
                    }
                    keep.insert(callee);
                }
                body.push(op);
            }
            draft.functions.push((f.sig, body));
        }
        draft
            .functions
            .retain(|(s, _)| !leaves.contains_key(&s.id) || keep.contains(&s.id));
        let m = draft.validate(&p.pool)?;
        stats.removed = p.layouts.len() - m.functions.len();
        p.layouts.retain(|id, _| m.by_id.contains_key(id));
        Ok(m)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Step::*;
    fn add(d: Slot, x: Slot, y: Slot) -> Step {
        binary(d, Add, x, y).unwrap()
    }
    fn find(body: &[Step], live: &[Slot]) -> Option<Chain> {
        let mut after = vec![BTreeSet::new(); body.len()];
        after.last_mut().unwrap().extend(live);
        chain(body, &after, 0)
    }

    #[test]
    fn coefficients_follow_copies_and_redefinitions() {
        let ops = [
            Copy(3, 2),
            add(4, 2, 3),
            add(2, 4, 4),
            add(5, 2, 2),
            add(6, 5, 4),
        ];
        let c = find(&ops, &[6]).unwrap();
        assert_eq!((c.base, c.dst, c.factor, c.adds), (2, 6, 10, 4));
        let ops = [add(3, 2, 2), add(4, 3, 3)];
        assert!(find(&ops, &[3, 4]).is_none());
    }
    #[test]
    fn never_erase_a_larger_dead_overflow() {
        let ops = [add(3, 2, 2), add(4, 3, 3), add(5, 3, 2)];
        // At x = 2^30, 4*x overflows and 3*x would succeed.
        let c = find(&ops, &[5]).unwrap();
        assert_eq!((c.end, c.factor), (1, 4));
        let ops: Vec<_> = (0..18).map(|_| add(2, 2, 2)).collect();
        assert_eq!(find(&ops, &[2]).unwrap().factor, 32768);
    }
    #[test]
    fn require_one_origin_and_no_side_entries_or_effects() {
        for op in [
            Label(1),
            Jump(2),
            Trap,
            Return,
            IfEqual(3, 2, 1),
            Read {
                dst: 5,
                index: 6,
                table: false,
            },
            Call {
                callee: 4,
                args: vec![2],
                dst: 3,
            },
            binary(4, c::Arithmetic::Rem, 3, 2).unwrap(),
            binary(4, c::Arithmetic::Sub, 3, 2).unwrap(),
            add(4, 3, 5),
        ] {
            let ops = [add(3, 2, 2), op, add(4, 3, 3)];
            assert!(find(&ops, &[4]).is_none());
        }
    }
    #[test]
    fn compare_core_at_the_last_valid_product_and_first_overflow() {
        let value = |n: u32| c::Value::UInt {
            ty: c::UInt::U32,
            value: u64::from(n),
        };
        let Scalar {
            kernel: product, ..
        } = binary(3, Mul, 2, 4).unwrap()
        else {
            unreachable!()
        };
        for k in (3u32..=512).chain([1023, 1024, 32767, 65535]) {
            let mut ops = Vec::new();
            let mut x = 2;
            for bit in (0..k.ilog2()).rev() {
                ops.push(add(3, x, x));
                if k & (1 << bit) != 0 {
                    ops.push(add(3, 3, 2));
                }
                x = 3;
            }
            let plan = find(&ops, &[3]).unwrap();
            assert_eq!((plan.end + 1, u32::from(plan.factor)), (ops.len(), k));
            let limit = u32::MAX / k;
            for n in [0, 1, limit - 1, limit, limit + 1, u32::MAX] {
                let original = ops.iter().try_fold(value(n), |acc, op| {
                    let Scalar { kernel, args, .. } = op else {
                        unreachable!()
                    };
                    let operand = |s| if s == 2 { value(n) } else { acc.clone() };
                    kernel.execute(&[operand(args[0]), operand(args[1])])
                });
                let folded = product.execute(&[value(n), value(k)]);
                assert_eq!(original, folded);
                assert_eq!(
                    folded,
                    n.checked_mul(k)
                        .map(value)
                        .ok_or(c::ExecutionError::Trap(c::Trap::Overflow))
                );
            }
        }
    }

    #[test]
    fn keep_original_call_if_the_addend_would_be_clobbered() {
        let leaf = Leaf {
            input: 1,
            factor: 8,
            extra: Some(0),
        };
        let mut body = vec![];
        assert!(!leaf.replace(2, &[2, 3], &mut body).unwrap());
        assert!(body.is_empty());
        assert!(leaf.replace(3, &[2, 3], &mut body).unwrap());
        assert_eq!(arithmetic(&body[0], Mul), Some((3, 3, 8)));
        assert_eq!(arithmetic(&body[1], Add), Some((3, 3, 2)));
    }
}
