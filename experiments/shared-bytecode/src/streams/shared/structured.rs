//! Recover the structured subset from the validated steps alone. The
//! dispatch backend accepts any validated CFG. This backend rejects
//! graphs that don't match the nesting and join checks below.
use super::*;
use std::fmt::Write;

#[derive(Default)]
struct Folds {
    // Each key identifies one operand of a single consumer. Its value
    // names the producing step, never a copied snippet of source text.
    producer: BTreeMap<(usize, Slot), usize>,
    omitted: BTreeSet<usize>,
    remaining: BTreeSet<Slot>,
}

impl Folds {
    fn plan(f: &Function) -> Self {
        let flow = &f.flow;
        // If a slot's entire history consists of write/read pairs
        // within single-entry straight-line segments, each write can
        // be considered independently, even in duplicated LLBC arms.
        let mut invalid: BTreeSet<_> = f.sig.args.iter().copied().collect();
        let mut pending = BTreeSet::new();
        for (i, op) in f.body.iter().enumerate() {
            for &s in &flow[i].reads {
                if !pending.remove(&s) {
                    invalid.insert(s);
                }
            }
            for &s in &flow[i].writes {
                if !pending.insert(s) {
                    invalid.insert(s);
                }
            }
            if matches!(
                op,
                Step::Label(_) | Step::Jump(_) | Step::Return | Step::Trap | Step::IfEqual(..)
            ) {
                invalid.append(&mut pending);
            }
        }
        invalid.append(&mut pending);
        let mut plan = Self::default();
        let mut stack = Vec::<(Slot, usize)>::new();
        for (i, op) in f.body.iter().enumerate() {
            // Pop a contiguous suffix in reverse operand order. The
            // result evaluates producers once, left to right, before the
            // consumer. In particular, two checked effects never swap.
            for &arg in flow[i].reads.iter().rev() {
                if let Some(&(s, at)) = stack.last()
                    && s == arg
                {
                    stack.pop();
                    plan.producer.insert((i, s), at);
                    plan.omitted.insert(at);
                }
            }
            match op {
                Step::Copy(d, _) | Step::Read { dst: d, .. } | Step::Scalar { dst: d, .. }
                    if !invalid.contains(d) =>
                {
                    stack.push((*d, i));
                }
                _ => stack.clear(),
            }
        }
        {
            // Record construction often has two runs of straight copies.
            // Thread single-use aliases into the returned fields only when
            // all remaining operations are copies, with no source overwrite.
            for (end, op) in f.body.iter().enumerate() {
                if !matches!(op, Step::Return) {
                    continue;
                }
                let mut users: BTreeMap<_, _> = f.sig.outputs.iter().map(|s| (*s, end)).collect();
                let mut written = BTreeSet::new();
                for i in (0..end).rev() {
                    let Step::Copy(d, x) = f.body[i] else { break };
                    if let Some(consumer) = users.remove(&d)
                        && !invalid.contains(&d)
                        && !written.contains(&x)
                        && !plan.producer.contains_key(&(i, x))
                        && !plan.omitted.contains(&i)
                    {
                        plan.producer.insert((consumer, d), i);
                        plan.omitted.insert(i);
                    }
                    written.insert(d);
                    users.insert(x, i);
                }
            }
        }
        for (i, op) in flow.iter().enumerate() {
            if !plan.omitted.contains(&i) {
                plan.remaining.extend(&op.writes);
            }
        }
        plan
    }
}

struct Writer<'a> {
    code: &'a mut String,
    module: &'a Module,
    f: &'a Function,
    folds: Folds,
    public: Option<&'a Layout>,
    pos: usize,
    loops: Vec<(usize, usize)>,
}
pub(super) fn emit(
    code: &mut String,
    module: &Module,
    f: &Function,
    public: Option<&Layout>,
) -> Result<()> {
    let folds = Folds::plan(f);
    let s = &f.sig;
    for k in s
        .types
        .keys()
        .filter(|x| !s.args.contains(x) && folds.remaining.contains(x))
    {
        writeln!(code, "let x{k};")?;
    }
    if let Some(layout) = public {
        writeln!(code, "slice(b);")?;
        for &(t, x) in &layout.args[1..] {
            if t == Flag {
                writeln!(code, "x{x}=flag(x{x});")?;
            } else {
                writeln!(code, "word(x{x});")?;
            }
        }
    }
    let mut allocated = BTreeSet::new();
    for step in &f.body {
        if let Step::Call { callee, .. } = step {
            let width = module.functions[module.by_id[callee]].sig.outputs.len();
            if width > 1 && allocated.insert(callee) {
                writeln!(code, "const r{callee}={};", js::storage(width))?;
            }
        }
    }
    let mut w = Writer {
        code,
        module,
        f,
        folds,
        public,
        pos: 1,
        loops: vec![],
    };
    w.sequence(f.body.len(), false)
        .map_err(|e| format!("structure f{} step {}: {e}", f.sig.id, w.pos))?;
    if w.pos != f.body.len() {
        return Err("unfinished function".into());
    }
    Ok(())
}
impl Writer<'_> {
    fn operand(&self, consumer: usize, s: Slot) -> String {
        if let Some(&at) = self.folds.producer.get(&(consumer, s)) {
            return self.rhs(at);
        }
        if let Some(&(id, field)) = self.f.results.fields.get(&s)
            && self.module.functions[self.module.by_id[&id]]
                .sig
                .outputs
                .len()
                > 1
        {
            return format!("r{id}.v{field}");
        }
        if s == LENGTH {
            "b.length".to_string()
        } else if let Some(v) = self.module.constants.get(&s) {
            v.to_string()
        } else {
            format!("x{s}")
        }
    }
    fn rhs(&self, i: usize) -> String {
        let arg = |s| self.operand(i, s);
        match &self.f.body[i] {
            Step::Copy(_, s) => arg(*s),
            Step::Read { index, table, .. } => format!(
                "read({},{})",
                if *table { "table" } else { "b" },
                arg(*index)
            ),
            Step::Scalar { kernel, args, .. } => {
                use c::Operation::*;
                let x = arg(args[0]);
                match kernel.ir().blocks[0].instructions[0].operation {
                    Binary { op, .. } => format!("{}({x},{})", js::arithmetic(op), arg(args[1])),
                    Cast { .. } => x,
                    Not(_) => format!("(+!{x})"),
                    Compare { op, .. } => {
                        use c::Comparison::*;
                        let cmp = match op {
                            Equal => "===",
                            NotEqual => "!==",
                            Less => "<",
                            Greater => ">",
                            _ => unreachable!(),
                        };
                        format!("(+({x}{cmp}{}))", arg(args[1]))
                    }
                    _ => unreachable!(),
                }
            }
            _ => unreachable!(),
        }
    }
    // Inside a switch arm the first jump other than a loop transfer
    // ends that arm. The caller verifies all these jumps have one join.
    fn sequence(&mut self, end: usize, arm: bool) -> Result<()> {
        while self.pos < end {
            let i = self.pos;
            if self.folds.omitted.contains(&i) {
                self.pos += 1;
                continue;
            }
            match &self.f.body[i] {
                Step::Label(head) => {
                    // The frontend always appends a final backedge,
                    // even when an earlier instruction is terminal.
                    let back = (i + 1..end)
                        .rev()
                        .find(|&j| matches!(self.f.body[j],Step::Jump(l) if l==*head))
                        .ok_or("missing loop backedge")?;
                    if back + 1 >= end {
                        return Err("missing loop exit".into());
                    }
                    let Step::Label(exit) = self.f.body[back + 1] else {
                        return Err("missing loop exit label".into());
                    };
                    self.loops.push((*head, exit));
                    writeln!(self.code, "L{head}:for(;;){{")?;
                    self.pos += 1;
                    self.sequence(back, false)?;
                    self.loops.pop();
                    writeln!(self.code, "}}")?;
                    self.pos = back + 2;
                    continue;
                }
                Step::IfEqual(..) => {
                    self.select(end)?;
                    continue;
                }
                Step::Jump(l) => {
                    if let Some(&(head, _)) =
                        self.loops.iter().rev().find(|(a, b)| l == a || l == b)
                    {
                        writeln!(
                            self.code,
                            "{} L{head};",
                            if *l == head { "continue" } else { "break" }
                        )?;
                    } else if arm {
                        return Ok(());
                    } else {
                        return Err("jump outside region".into());
                    }
                }
                Step::Scalar { dst, .. } | Step::Copy(dst, _) | Step::Read { dst, .. } => {
                    writeln!(self.code, "x{dst}={};", self.rhs(i))?
                }
                Step::Call { callee, dst, args } => {
                    let n = self.module.functions[self.module.by_id[callee]]
                        .sig
                        .outputs
                        .len();
                    let slots = (*dst..dst + n)
                        .map(|s| format!("x{s}"))
                        .collect::<Vec<_>>()
                        .join(",");
                    if n > 1 {
                        write!(self.code, "f{callee}(b")?;
                    } else {
                        write!(self.code, "{slots}=f{callee}(b")?;
                    }
                    for s in args {
                        write!(self.code, ",{}", self.operand(i, *s))?;
                    }
                    if n > 1 {
                        writeln!(self.code, ",r{callee});")?;
                        for field in 0..n {
                            let s = dst + field;
                            if !self.f.results.fields.contains_key(&s) {
                                writeln!(self.code, "x{s}=r{callee}.v{field};")?;
                            }
                        }
                    } else {
                        writeln!(self.code, ");")?;
                    }
                }
                Step::Return => {
                    let fields = self
                        .f
                        .sig
                        .outputs
                        .iter()
                        .map(|&s| self.operand(i, s))
                        .collect::<Vec<_>>();
                    if let Some(layout) = self.public {
                        let cast = |t: Ty| if t == Flag { "!!" } else { "" };
                        if layout.fields.is_empty() {
                            writeln!(self.code, "return {}{};", cast(layout.result), fields[0])?;
                        } else {
                            write!(self.code, "return {{")?;
                            for ((key, t), value) in layout.fields.iter().zip(fields) {
                                write!(
                                    self.code,
                                    "{}:{}{value},",
                                    serde_json::to_string(key)?,
                                    cast(*t)
                                )?;
                            }
                            writeln!(self.code, "}};")?;
                        }
                    } else if fields.len() > 1 {
                        for (k, value) in fields.iter().enumerate() {
                            writeln!(self.code, "out.v{k}={value};")?;
                        }
                        writeln!(self.code, "return out;")?;
                    } else {
                        writeln!(self.code, "return {};", fields[0])?;
                    }
                }
                Step::Trap => writeln!(self.code, "panic();")?,
            }
            self.pos += 1;
        }
        if arm {
            return Err("no join".into());
        }
        Ok(())
    }
    fn select(&mut self, end: usize) -> Result<()> {
        let start = self.pos;
        let Step::IfEqual(x, _, _) = self.f.body[start] else {
            unreachable!()
        };
        let mut arms = BTreeMap::<usize, Vec<u32>>::new();
        let mut keys = BTreeSet::new();
        while self.pos < end {
            let Step::IfEqual(a, y, dest) = self.f.body[self.pos] else {
                break;
            };
            let &n = self
                .module
                .constants
                .get(&y)
                .ok_or("nonliteral match key")?;
            if a != x || !keys.insert(n) {
                return Err("nonuniform tests or repeated key".into());
            }
            arms.entry(dest).or_default().push(n);
            self.pos += 1;
        }
        if self.pos == end {
            return Err("no default edge".into());
        }
        let fallback = match self.f.body[self.pos] {
            Step::Jump(l) => {
                arms.entry(l).or_default();
                Some(l)
            }
            Step::Trap => None,
            _ => return Err("invalid default".into()),
        };
        self.pos += 1;
        let value = self.operand(start, x);
        let simple = arms.len() == 2 && keys.len() == 1 && fallback.is_some();
        if !simple {
            writeln!(self.code, "switch({value}){{")?;
        }
        let mut join = None;
        while !arms.is_empty() {
            if self.pos >= end {
                return Err("missing arm".into());
            }
            let Step::Label(l) = self.f.body[self.pos] else {
                return Err("arm entry".into());
            };
            let tags = arms.remove(&l).ok_or("unexpected arm")?;
            if simple {
                if join.is_none() {
                    let key = *keys.first().unwrap();
                    let neg = Some(l) == fallback;
                    if key == 0 {
                        // Every value is an unsigned integer or numeric bool.
                        writeln!(self.code, "if({}{value}){{", if neg { "" } else { "!" })?;
                    } else {
                        let relation = if neg { "!==" } else { "===" };
                        writeln!(self.code, "if({value}{relation}{key}){{")?;
                    }
                } else {
                    writeln!(self.code, "else{{")?;
                }
            } else {
                for tag in tags {
                    writeln!(self.code, "case {tag}:")?;
                }
                if Some(l) == fallback {
                    writeln!(self.code, "default:")?;
                }
            }
            self.pos += 1;
            self.sequence(end, true)?;
            let Step::Jump(next) = self.f.body[self.pos] else {
                unreachable!()
            };
            if join.replace(next).is_some_and(|old| old != next) {
                return Err("different arm exits".into());
            }
            self.pos += 1;
            writeln!(self.code, "{}", if simple { "}" } else { "break;" })?;
        }
        if !simple {
            if fallback.is_none() {
                writeln!(self.code, "default:panic();")?;
            }
            writeln!(self.code, "}}")?;
        }
        if self.pos >= end || !matches!(self.f.body[self.pos],Step::Label(l) if Some(l)==join) {
            return Err("unexpected join".into());
        }
        self.pos += 1;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Step::*;
    use c::{Type, UInt};
    fn module(body: Vec<Step>, outputs: Vec<Slot>) -> Module {
        let mut d = Draft::default();
        d.begin(Signature {
            id: 1,
            types: (2..=9).map(|i| (i, Type::UInt(UInt::U8))).collect(),
            args: vec![2],
            outputs,
        });
        d.body = body;
        d.end();
        d.validate(&BTreeMap::from([(0, 20), (1, 21)])).unwrap()
    }
    fn generate(m: &Module) -> Result<String> {
        let mut code = String::new();
        emit(&mut code, m, &m.functions[0], None)?;
        Ok(code)
    }
    #[test]
    fn never_reorder_two_checked_reads() {
        let read = |dst, index| Read {
            dst,
            index,
            table: false,
        };
        let m = module(vec![Label(1), read(3, 20), read(4, 21), Return], vec![4, 3]);
        let code = generate(&m).unwrap();
        assert!(code.find("read(b,0)").unwrap() < code.find("read(b,1)").unwrap());
    }
    #[test]
    fn preserve_captured_values_before_writes() {
        let m = module(
            vec![Label(1), Copy(3, 2), Copy(2, 20), Copy(4, 3), Return],
            vec![4, 2],
        );
        let code = generate(&m).unwrap();
        assert!(
            code.contains("x3=x2;") && code.contains("out.v0=x3;\nout.v1=x2;\nreturn out;"),
            "{code}"
        );
    }
    #[test]
    fn keep_outer_loop_transfers() {
        let m = module(
            vec![
                Label(1),
                Label(2),
                Label(3),
                Jump(2),
                Jump(3),
                Label(4),
                Jump(5),
                Jump(2),
                Label(5),
                Return,
            ],
            vec![2],
        );
        let code = generate(&m).unwrap();
        assert!(code.contains("continue L2;") && code.contains("break L2;"));
    }
    #[test]
    fn reject_unstructured_jumps_and_mismatched_joins() {
        let m = module(vec![Label(1), Jump(2), Label(2), Return], vec![2]);
        assert!(generate(&m).is_err());
        let m = module(
            vec![
                Label(1),
                IfEqual(2, 20, 2),
                Jump(3),
                Label(2),
                Jump(4),
                Label(3),
                Jump(5),
                Label(4),
                Return,
                Label(5),
                Return,
            ],
            vec![2],
        );
        assert!(generate(&m).is_err());
    }
}
