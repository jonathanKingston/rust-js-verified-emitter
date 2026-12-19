use super::*;

fn invert(op: u8) -> u8 {
    match op {
        JE => JNE,
        JNE => JE,
        JLT => JGE,
        JGE => JLT,
        JGT => JLE,
        JLE => JGT,
        _ => unreachable!(),
    }
}
fn terminal(op: u8) -> bool {
    matches!(op, JMP | TRAP | RET)
}

// Remove syntactic branches left behind by structured lowering. Keep
// function entry labels even if the function is reached only by its export.
fn simplify(p: &mut Program) {
    loop {
        let old = p.code.len();
        let mut prev = 0;
        let mut jumps = vec![0; p.labels + 1];
        for ins in p.code.iter().rev() {
            if ins.op == LABEL {
                jumps[ins.label] = prev;
            } else {
                prev = if ins.op == JMP { ins.label } else { 0 };
            }
        }
        let mut used = vec![false; p.labels + 1];
        for f in p.layouts.values() {
            used[f.label] = true
        }
        for ins in &mut p.code {
            if ins.op != LABEL && ins.label != 0 {
                for _ in 0..p.labels {
                    let l = jumps[ins.label];
                    if l == 0 || l == ins.label {
                        break;
                    }
                    ins.label = l;
                }
                used[ins.label] = true;
            }
        }
        let mut dead = false;
        p.code.retain(|i| {
            if i.op == LABEL {
                if !used[i.label] {
                    return false;
                }
                dead = false;
            } else if dead {
                return false;
            }
            dead = terminal(i.op);
            true
        });
        let mut out: Vec<Ins> = vec![];
        for &i in &p.code {
            if i.op == LABEL {
                if let [.., cond, j] = out.as_mut_slice()
                    && j.op == JMP
                    && cond.label == i.label
                    && matches!(cond.op, JE..=JGT | JGE | JLE)
                {
                    cond.op = invert(cond.op);
                    cond.label = j.label;
                    out.pop();
                }
                if let Some(j) = out.last()
                    && j.op == JMP
                    && j.label == i.label
                {
                    out.pop();
                }
            }
            out.push(i);
        }
        p.code = out;
        if old == p.code.len() {
            break;
        }
    }
}

// Charon can duplicate an entire continuation after a short-circuit test.
// Partition instructions by their operation, slots and successor classes.
// The refinement includes both sides of every branch, even across back edges.
fn partition(p: &Program) -> (Vec<usize>, Vec<usize>) {
    let mut targets = vec![0; p.labels + 1];
    let mut ins = vec![];
    for &i in &p.code {
        if i.op == LABEL {
            targets[i.label] = ins.len()
        } else {
            ins.push(i)
        }
    }
    let mut classes = vec![0; ins.len() + 1];
    loop {
        let mut groups = BTreeMap::new();
        let mut refined = vec![0; ins.len() + 1];
        for (at, i) in ins.iter().enumerate() {
            let fall = if terminal(i.op) { 0 } else { classes[at + 1] };
            let jump = if i.label == 0 {
                0
            } else {
                classes[targets[i.label]]
            };
            let next = groups.len() + 1;
            refined[at] = *groups
                .entry((i.op, i.dst, i.x, i.y, fall, jump))
                .or_insert(next);
        }
        if classes == refined {
            break;
        }
        classes = refined;
    }
    (targets, classes)
}

// Redirect only explicit edges, retaining the original fall-through layout.
fn merge_targets(p: &mut Program) {
    let (targets, classes) = partition(p);
    let mut representative = BTreeMap::new();
    for i in &p.code {
        if i.op == LABEL {
            representative
                .entry(classes[targets[i.label]])
                .or_insert(i.label);
        }
    }
    for i in &mut p.code {
        if i.op != LABEL && i.label != 0 {
            i.label = representative[&classes[targets[i.label]]];
        }
    }
    simplify(p);
}

// After forwarding, instructions which used to refer to different
// temporaries can have exactly the same continuations. Give the first
// occurrence of each such continuation a label even if it was originally
// reached by fall-through only. Leave single-byte returns and traps alone.
fn share_tails(p: &mut Program) {
    let (_, classes) = partition(p);
    let mut first = BTreeSet::new();
    let mut labels = BTreeMap::new();
    let mut at = 0;
    for i in &p.code {
        if i.op == LABEL {
            continue;
        }
        if !terminal(i.op) && !first.insert(classes[at]) {
            labels.entry(classes[at]).or_insert_with(|| {
                p.labels += 1;
                p.labels
            });
        }
        at += 1;
    }
    at = 0;
    let mut emitted = BTreeSet::new();
    let mut code = vec![];
    for &i in &p.code {
        if i.op != LABEL {
            let class = classes[at];
            at += 1;
            if let Some(&label) = labels.get(&class) {
                if !emitted.insert(class) {
                    code.push(Ins::jump(JMP, label, 0, 0));
                    continue;
                }
                code.push(Ins::jump(LABEL, label, 0, 0));
            }
        }
        code.push(i);
    }
    p.code = code;
    simplify(p);
    merge_targets(p);
}

// A temporary may be forwarded only with one definition, one use, no
// branch/call in between, and no overwrite of its source in that interval.
// Parameters and return slots are live across implicit ABI edges.
fn forward(p: &mut Program) {
    let mut fixed = vec![false; p.slots];
    for f in p.layouts.values() {
        for &(_, s) in &f.args {
            fixed[s] = true
        }
        fixed[f.output..f.output + f.fields.len().max(1)].fill(true);
    }
    loop {
        let mut counts = vec![(0, 0); p.slots];
        for i in &p.code {
            counts[i.dst].0 += 1;
            counts[i.x].1 += 1;
            counts[i.y].1 += 1;
        }
        let mut changed = false;
        for a in 0..p.code.len().saturating_sub(1) {
            let i = p.code[a];
            let d = i.dst;
            if d == NONE || fixed[d] || counts[d] != (1, 1) {
                continue;
            }
            for b in a + 1..p.code.len() {
                let j = &mut p.code[b];
                if matches!(j.op, LABEL | RET | CALL | TRAP | JMP) {
                    break;
                }
                if j.x == d || j.y == d {
                    if i.op == MOV {
                        if j.x == d { j.x = i.x } else { j.y = i.x }
                    } else if b == a + 1 && j.op == MOV {
                        j.op = i.op;
                        j.x = i.x;
                        j.y = i.y;
                    } else {
                        break;
                    }
                    p.code.remove(a);
                    changed = true;
                    break;
                }
                if j.label != 0 || j.dst == i.x {
                    break;
                }
            }
            if changed {
                break;
            }
        }
        if !changed {
            break;
        }
    }
}

// A single record construction immediately before return can write
// directly into the ABI slots. Require distinct sources owned by this
// function, with no other writes to any result field. Callers still see
// consecutive fields. Redirect input initialization as well as code.
fn coalesce(p: &mut Program) {
    let called: BTreeSet<_> = p
        .code
        .iter()
        .filter(|i| i.op == CALL)
        .map(|i| i.label)
        .collect();
    let mut alias: Vec<_> = (0..p.slots).collect();
    for f in p.layouts.values() {
        let n = f.fields.len();
        if n == 0 {
            continue;
        }
        let writes: Vec<_> = p
            .code
            .iter()
            .enumerate()
            .filter(|(_, i)| (f.output..f.output + n).contains(&i.dst))
            .collect();
        if writes.len() != n {
            continue;
        }
        let first = writes[0].0;
        let mut sources = BTreeSet::new();
        if !writes.iter().enumerate().all(|(k, &(at, i))| {
            at == first + k
                && i.op == MOV
                && i.dst == f.output + k
                && (f.output + n..f.end).contains(&i.x)
                // A caller may read an earlier result while setting up
                // arguments for another call to this function. Keep its
                // inputs and outputs disjoint through the last argument.
                && !(called.contains(&f.label) && f.args.iter().any(|&(_, input)| input == i.x))
                && sources.insert(i.x)
        }) || !p.code.get(first + n).is_some_and(|i| i.op == RET)
        {
            continue;
        }
        for (_, i) in writes {
            alias[i.x] = i.dst
        }
    }
    for (_, f) in &mut p.exports {
        for (_, s) in &mut f.args {
            *s = alias[*s]
        }
    }
    p.code.retain_mut(|i| {
        i.dst = alias[i.dst];
        i.x = alias[i.x];
        i.y = alias[i.y];
        i.op != MOV || i.dst != i.x
    });
}

fn fuse(p: &mut Program) {
    let mut reads = vec![0; p.slots];
    for i in &p.code {
        reads[i.x] += 1;
        reads[i.y] += 1;
    }
    // Only a private temporary consumed immediately by a conditional.
    for f in p.layouts.values() {
        for &(_, s) in &f.args {
            reads[s] += 1
        }
        for s in &mut reads[f.output..f.output + f.fields.len().max(1)] {
            *s += 1;
        }
    }
    let mut out: Vec<Ins> = vec![];
    for mut i in std::mem::take(&mut p.code) {
        if i.op == ADD && i.dst == i.x && p.pool.get(&1) == Some(&i.y) {
            i.op = INC;
            i.x = 0;
            i.y = 0;
        }
        if matches!(i.op, JE | JNE)
            && p.pool.get(&0) == Some(&i.y)
            && let Some(&last) = out.last()
            && last.dst == i.x
            && reads[i.x] == 1
            && matches!(last.op, EQ..=GT | NOT)
        {
            let test = match last.op {
                EQ => JE,
                NE => JNE,
                LT => JLT,
                GT => JGT,
                NOT => JE,
                _ => unreachable!(),
            };
            i.op = if i.op == JE { invert(test) } else { test };
            i.x = last.x;
            if last.op != NOT {
                i.y = last.y
            }
            out.pop();
        }
        // idx < len <= u32::MAX implies both the byte read and idx+1
        // are safe. Never fold an isolated read or an intervening label.
        if let [.., test, get] = out.as_slice()
            && i.op == INC
            && test.op == JGE
            && test.x == i.dst
            && test.y == LENGTH
            && get.op == INDEX
            && get.x == i.dst
            && get.dst != i.dst
        {
            i = Ins {
                op: NEXT,
                dst: get.dst,
                x: get.x,
                y: NONE,
                label: test.label,
            };
            out.truncate(out.len() - 2);
        }
        out.push(i)
    }
    p.code = out;
}

fn text(out: &mut Vec<u8>, s: &str) -> Result<()> {
    out.push(s.len().try_into()?);
    out.extend(s.as_bytes());
    Ok(())
}

type Frame = std::ops::Range<Slot>;

#[derive(Default)]
struct Frames {
    entries: Vec<Frame>,
    components: Vec<Vec<Frame>>,
}

// Called before control-flow rewrites. Each body starts with its unique
// layout label, after all its transitive callees have been emitted.
// Only one entry without callers can be active at a time. In packed mode
// additionally overlay helper storage in disconnected call graphs. No
// two functions from different components can participate in one call,
// even indirectly. Inside a component helpers keep distinct ABI slots.
fn frames(p: &Program, pack: bool) -> Result<Frames> {
    let mut frames = Frames::default();
    let functions: BTreeMap<_, _> = p.layouts.values().map(|f| (f.label, f)).collect();
    let mut caller = 0;
    let mut called = BTreeSet::new();
    let mut links = vec![vec![]; p.labels + 1];
    for ins in &p.code {
        if ins.op == LABEL && functions.contains_key(&ins.label) {
            caller = ins.label;
        }
        if ins.op == CALL {
            if caller == 0 || !functions.contains_key(&ins.label) {
                return Err("unknown call graph edge".into());
            }
            called.insert(ins.label);
            links[caller].push(ins.label);
            links[ins.label].push(caller);
        }
    }
    let mut seen = BTreeSet::new();
    for &entry in functions.keys() {
        let mut pending = vec![entry];
        let mut component = vec![];
        while let Some(label) = pending.pop() {
            if !seen.insert(label) {
                continue;
            }
            let f = functions[&label];
            if !called.contains(&label) {
                frames.entries.push(f.output..f.end);
            } else if pack {
                component.push(f.output..f.end);
            }
            pending.extend(&links[label]);
        }
        if !component.is_empty() {
            component.sort_by_key(|r| r.start);
            frames.components.push(component);
        }
    }
    Ok(frames)
}

fn encode(p: &Program, frames: &Frames) -> Result<Vec<u8>> {
    let mode = compact::FULL;
    let mut groups = matching::find(p);
    groups.retain(|_, cases| cases.table_bytes() <= 16 * cases.count);
    let mut used = BTreeSet::from([LENGTH]);
    let mut until = 0;
    for (at, i) in p.code.iter().enumerate() {
        if let Some(cases) = groups.get(&at) {
            until = at + cases.count;
        }
        used.extend([i.dst, i.x]);
        if at >= until {
            used.insert(i.y);
        }
    }
    for (_, f) in &p.exports {
        for &(_, s) in &f.args[1..] {
            used.insert(s);
        }
        used.extend(f.output..f.output + f.fields.len().max(1));
    }
    used.remove(&NONE);
    let literals: Vec<_> = p.pool.iter().filter(|&(_, s)| used.contains(s)).collect();
    if literals.len() > 255 - LEN as usize {
        return Err("too many live slots".into());
    }
    let mut slots = vec![0; p.slots];
    for (index, &(_, s)) in literals.iter().enumerate() {
        slots[*s] = 255 - index as u8;
        used.remove(s);
    }
    let total = used.len() - 1 + literals.len();
    let limit = 256 - literals.len();
    let assign = |slots: &mut [u8], id: Slot, index: usize| -> Result<()> {
        if index >= limit {
            return Err("too many live slots".into());
        }
        slots[id] = index as u8;
        Ok(())
    };
    let mut cursor = LEN as usize + 1;
    slots[LENGTH] = LEN;
    used.remove(&LENGTH);
    for frame in &frames.entries {
        let mut next = LEN as usize + 1;
        for id in frame.clone() {
            if used.remove(&id) {
                assign(&mut slots, id, next)?;
                next += 1;
            }
        }
        cursor = cursor.max(next);
    }
    let helpers = cursor;
    for component in &frames.components {
        let mut next = helpers;
        for frame in component {
            for id in frame.clone() {
                if used.remove(&id) {
                    assign(&mut slots, id, next)?;
                    next += 1;
                }
            }
        }
        cursor = cursor.max(next);
    }
    if std::env::var_os("STREAM_SLOT_STATS").is_some() {
        let allocated = cursor + used.len() + literals.len() - LEN as usize - 1;
        eprintln!("{mode} {total} {allocated} {}", literals.len());
    }
    for (i, &id) in used.iter().enumerate() {
        assign(&mut slots, id, cursor + i)?;
    }
    let mut out = vec![4, mode];
    out.extend(u16::try_from(p.data.len())?.to_le_bytes());
    out.extend(&p.data);
    out.push(literals.len().try_into()?);
    for (&n, _) in literals {
        super::super::uint(&mut out, u64::from(n));
    }
    let mut patches = vec![];
    let mut offsets = vec![0; p.labels + 1];
    out.push(p.exports.len().try_into()?);
    for (name, f) in &p.exports {
        text(&mut out, name)?;
        patches.push((out.len(), f.label));
        out.extend([0, 0, (f.args.len() - 1).try_into()?]);
        for &(t, s) in &f.args[1..] {
            out.extend([slots[s], u8::from(t == Flag)]);
        }
        out.extend([slots[f.output], f.fields.len().try_into()?]);
        if f.fields.is_empty() {
            out.push(u8::from(f.result == Flag))
        }
        for (key, t) in &f.fields {
            text(&mut out, key)?;
            out.push(u8::from(*t == Flag))
        }
    }
    let mut branches = vec![];
    let size = out.len();
    out.extend([0, 0]);
    let mut until = 0;
    for (at, &i) in p.code.iter().enumerate() {
        if at < until {
            continue;
        }
        if let Some(cases) = groups.get(&at) {
            cases.emit(slots[i.x], &mut out, &mut patches);
            until = at + cases.count;
            continue;
        }
        if i.op == LABEL {
            offsets[i.label] = out.len();
            continue;
        }
        let start = out.len();
        let [d, x, y] = [slots[i.dst], slots[i.x], slots[i.y]];
        if let Some(tag) = compact::bump(i.op, d) {
            out.push(tag);
        } else {
            out.push(i.op);
            for r in [d, x, y] {
                if r != 0 {
                    out.push(r)
                }
            }
        }
        if i.label != 0 {
            branches.push((start, out.len(), i.label));
            patches.push((out.len(), i.label));
            out.extend([0, 0]);
        }
    }
    branches::relax(out, size, &offsets, &patches, &branches)
}
pub(super) fn write(mut p: Program, out: &str) -> Result<()> {
    let frames = frames(&p, true)?;
    simplify(&mut p);
    merge_targets(&mut p);
    share_tails(&mut p);
    forward(&mut p);
    fuse(&mut p);
    coalesce(&mut p);
    share_tails(&mut p);
    init::clear(&mut p);
    init::terminals(&mut p.code, p.labels);
    late::allocate(&mut p);
    compact::immediate(&mut p);
    compact::fuse(&mut p.code);
    let canonical = encode(&p, &frames)?;
    std::fs::write(format!("{out}.bin"), columns::pack(&canonical)?)?;
    Ok(())
}
