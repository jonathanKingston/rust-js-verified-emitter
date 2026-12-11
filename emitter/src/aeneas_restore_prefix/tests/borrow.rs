//! Match the original restore observation roles against the relocated, validated
//! Core graph. These are Charon sites from the retained source provenance
//! replay, not authorities for a new source or host binding.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Origin {
    Snapshot,
    Zero,
    One,
    Cursor,
    WideCursor,
    Advanced,
    Read(usize),
    Other,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Effect {
    Field(Origin, usize),
    Length(Origin),
    Guard(Origin),
    Index(Origin),
    Append,
    Advance,
}

use Effect::*;
use Origin::*;

// The index event includes Core's own fresh length read before element access.
// The normal loop exit reads next_id at its own site.
const STEP: &[(u64, Effect)] = &[
    (3207, Field(Snapshot, 0)),
    (3222, Field(Snapshot, 1)),
    (3252, Field(Snapshot, 2)),
    (3262, Length(Read(2))),
    (3264, Guard(Read(3))),
    (3296, Field(Snapshot, 2)),
    (3311, Index(Read(5))),
    (3320, Field(Read(6), 2)),
    (3351, Field(Read(6), 0)),
    (3362, Field(Read(6), 0)),
    (3364, Field(Snapshot, 1)),
    (3401, Field(Read(6), 0)),
    (3403, Field(Read(6), 1)),
    (3451, Append),
    (3456, Field(Read(6), 0)),
    (3459, Advance),
];
const LOOP_EXIT: (u64, Effect) = (3274, Field(Snapshot, 1));

struct Matcher<'a> {
    restore: &'a c::Function,
    caps: &'a [c::HostCapability],
    targets: &'a HostTargets,
    snapshot: c::RecordId,
    row: c::RecordId,
    header: c::BlockId,
}

#[derive(Clone, Debug)]
struct Observation {
    effect: Effect,
    block: usize,
    value: usize,
}

fn runtime_effect(effect: Effect, path: &[(u64, Effect)]) -> Value {
    let receiver_site = |origin| match origin {
        Snapshot => 1156,
        Read(index) => path[index].0,
        _ => unreachable!("matched wire receiver"),
    };
    match effect {
        Field(receiver, field) => json!({
            "kind": "field", "receiverSite": receiver_site(receiver), "field": field,
            "recordRole": if receiver == Snapshot { "snapshot" } else { "row" },
        }),
        Length(receiver) => json!({"kind": "length", "receiverSite": receiver_site(receiver)}),
        Index(receiver) => json!({"kind": "index", "receiverSite": receiver_site(receiver)}),
        Guard(_) | Append | Advance => Value::Null,
    }
}

impl Matcher<'_> {
    fn effect(
        &self,
        operation: &c::Operation,
        origin: &impl Fn(c::ValueId) -> Origin,
    ) -> Result<Option<Effect>, &'static str> {
        use c::{Operation as Op, Type as Ty, UInt};
        let effect = match *operation {
            Op::HostCall {
                capability,
                ref arguments,
            } => {
                let [receiver] = arguments.as_slice() else {
                    return Err("restore projection requires one captured receiver");
                };
                let receiver = origin(*receiver);
                let cap = self
                    .caps
                    .get(capability.0)
                    .ok_or("unknown restore capability")?;
                let field = self
                    .targets
                    .wire_fields
                    .iter()
                    .find(|field| field.capability == capability)
                    .ok_or("restore must use a wire field")?
                    .field;
                let word = Ty::UInt(UInt::U32);
                let (record, result) = match (receiver, field) {
                    (Snapshot, 0 | 1) => (self.snapshot, word),
                    (Snapshot, 2) => (self.snapshot, Ty::WireVector(self.row)),
                    (Read(_), 0) => (self.row, word),
                    (Read(_), 1) => (self.row, Ty::Bool),
                    (Read(_), 2) => (self.row, Ty::String),
                    _ => return Err("restore field differs from its original receiver or ordinal"),
                };
                if cap.parameters != [Ty::WireRecord(record)]
                    || cap.result != result
                    || cap.name != format!("@wire/{}/{field}", record.0)
                {
                    return Err("restore field differs from its nominal role");
                }
                Field(receiver, field)
            }
            Op::WireVectorLength(value) => Length(origin(value)),
            Op::Compare {
                ty: Ty::UInt(UInt::Usize),
                op: c::Comparison::Less,
                left,
                right,
            } if origin(left) == WideCursor => Guard(origin(right)),
            Op::WireVectorIndex { vector, index } => {
                if origin(index) != WideCursor {
                    return Err("restore index differs from the checked full-width cursor");
                }
                Index(origin(vector))
            }
            Op::VectorAppendWithCapacityTrap { .. } => Append,
            Op::Binary {
                ty: UInt::U32,
                op: c::Arithmetic::Add,
                overflow: c::Overflow::Checked,
                left,
                right,
            } if (origin(left), origin(right)) == (Cursor, One) => Advance,
            _ => return Ok(None),
        };
        Ok(Some(effect))
    }

    fn path(&self, choices: &[bool], continued: bool) -> Result<Vec<Observation>, &'static str> {
        let mut current = c::BlockId(0);
        let mut incoming = vec![Snapshot];
        let mut choices = choices.iter();
        let mut trace = Vec::<Observation>::new();
        let mut entered = false;
        for _ in &self.restore.blocks {
            let body = self
                .restore
                .blocks
                .get(current.0)
                .ok_or("unknown restore block")?;
            if current == self.header {
                let [Snapshot, _, cursor, previous] = incoming.as_mut_slice() else {
                    return Err("restore loop differs from its captured Snapshot and cursor");
                };
                if entered {
                    if continued
                        && choices.next().is_none()
                        && *cursor == Advanced
                        && *previous == Read(STEP.len() - 2)
                    {
                        return Ok(trace);
                    }
                    return Err("restore back edge lost the checked cursor or final ID");
                }
                if (*cursor, *previous) != (Zero, Zero) {
                    return Err("restore loop must use its original zero initializer");
                }
                *cursor = Cursor;
                entered = true;
            }
            if incoming.len() != body.parameters.len() {
                return Err("restore edge has different captured operands");
            }
            let mut values = body
                .parameters
                .iter()
                .map(|(id, _)| *id)
                .zip(incoming)
                .collect::<BTreeMap<_, _>>();
            for instruction in &body.instructions {
                use c::Operation as Op;
                let origin = |value| values.get(&value).copied().unwrap_or(Other);
                let result = match self.effect(&instruction.operation, &origin)? {
                    Some(effect) => {
                        let read = Read(trace.len());
                        trace.push(Observation {
                            effect,
                            block: current.0,
                            value: instruction.result.0,
                        });
                        if effect == Advance { Advanced } else { read }
                    }
                    None => match instruction.operation {
                        Op::Copy(value) => origin(value),
                        Op::Literal(c::Value::UInt {
                            ty: c::UInt::U32,
                            value: 0,
                        }) => Zero,
                        Op::Literal(c::Value::UInt {
                            ty: c::UInt::U32,
                            value: 1,
                        }) => One,
                        Op::Cast {
                            value,
                            target: c::UInt::Usize,
                        } if origin(value) == Cursor => WideCursor,
                        _ => Other,
                    },
                };
                values.insert(instruction.result, result);
            }
            let edge = match &body.terminator {
                c::Terminator::Jump(edge) => edge,
                c::Terminator::Branch { yes, no, condition } => {
                    if current == self.header
                        && !matches!(
                            trace.last(), Some(Observation { effect: Guard(_), value, .. }) if *value == condition.0
                        )
                    {
                        return Err("restore branch lost the checked full-width length test");
                    }
                    match choices.next() {
                        Some(true) => yes,
                        Some(false) => no,
                        None => return Err("unexpected branch in original restore path"),
                    }
                }
                c::Terminator::Return(_) if !continued && choices.next().is_none() => {
                    return Ok(trace);
                }
                _ => return Err("restore path terminated before its original exit"),
            };
            current = edge.target;
            incoming = edge
                .arguments
                .iter()
                .map(|value| values.get(value).copied().unwrap_or(Other))
                .collect();
        }
        Err("restore path has an unexpected cycle")
    }
}

fn match_schedule(
    restore: &c::Function,
    caps: &[c::HostCapability],
    targets: &HostTargets,
    snapshot: c::RecordId,
    row: c::RecordId,
) -> Result<Value, &'static str> {
    let mut headers = restore.blocks.iter().enumerate().filter(|(_, block)| {
        block
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.operation, c::Operation::WireVectorLength(_)))
    });
    let (header, _) = headers.next().ok_or("restore lost its length guard")?;
    if headers.next().is_some() {
        return Err("restore gained another guard block");
    }
    let matcher = Matcher {
        restore,
        caps,
        targets,
        snapshot,
        row,
        header: c::BlockId(header),
    };
    let exit = [&STEP[..5], &[LOOP_EXIT]].concat();
    type SourcePath<'a> = (&'a [bool], bool, &'a [(u64, Effect)]);
    let paths: &[SourcePath<'_>] = &[
        (&[true], false, &STEP[..1]),
        (&[false, true], false, &STEP[..2]),
        (&[false, false, false], false, &exit),
        (&[false, false, true, false], false, &STEP[..9]),
        (&[false, false, true, true, false], false, &STEP[..11]),
        (&[false, false, true, true, true, true], false, &STEP[..11]),
        (&[false, false, true, true, true, false], true, STEP),
    ];
    paths
        .iter()
        .map(|(choices, continued, source)| {
            let target = matcher.path(choices, *continued)?;
            if !target
                .iter()
                .map(|site| site.effect)
                .eq(source.iter().map(|(_, effect)| *effect))
            {
                return Err("restore source and target observations differ");
            }
            let sites = source
                .iter()
                .zip(target)
                .map(|((id, effect), target)| {
                    json!({
                        "llbcSite": id, "coreBlock": target.block, "coreValue": target.value,
                        "wireEffect": runtime_effect(*effect, source),
                    })
                })
                .collect::<Vec<_>>();
            Ok(json!({"choices": choices, "continues": continued, "sites": sites}))
        })
        .collect::<Result<Vec<_>, _>>()
        .map(Value::Array)
}

pub(super) fn check(
    restore: &c::Function,
    capabilities: &[c::HostCapability],
    targets: &HostTargets,
    snapshot: c::RecordId,
    row: c::RecordId,
) -> Value {
    let check = |body| match_schedule(body, capabilities, targets, snapshot, row);
    let receipt = check(restore).unwrap();
    let continued = receipt
        .as_array()
        .unwrap()
        .iter()
        .find(|path| path["continues"] == true)
        .unwrap();
    let site = |id: u64| {
        let item = continued["sites"]
            .as_array()
            .unwrap()
            .iter()
            .find(|site| site["llbcSite"] == id)
            .unwrap();
        let block = item["coreBlock"].as_u64().unwrap() as usize;
        let value = item["coreValue"].as_u64().unwrap() as usize;
        let position = restore.blocks[block]
            .instructions
            .iter()
            .position(|instruction| instruction.result.0 == value)
            .unwrap();
        (block, position)
    };
    let (lookup, index) = site(3311);
    let (tail, after_append) = site(3456);
    let (append_block, append) = site(3451);
    assert_eq!(append_block, tail);
    let mut wrong_index = restore.clone();
    let block = &mut wrong_index.blocks[lookup];
    let (length, _) = block
        .parameters
        .iter()
        .rev()
        .find(|(_, ty)| *ty == c::Type::UInt(c::UInt::Usize))
        .unwrap();
    let c::Operation::WireVectorIndex { index: operand, .. } =
        &mut block.instructions[index].operation
    else {
        unreachable!()
    };
    *operand = *length;
    assert!(check(&wrong_index).is_err());

    let mut cached = restore.clone();
    cached.blocks[tail].instructions[after_append].operation =
        c::Operation::Literal(c::Value::UInt {
            ty: c::UInt::U32,
            value: 1,
        });
    assert!(check(&cached).is_err());

    let mut reordered = restore.clone();
    let operations = &mut reordered.blocks[tail].instructions;
    let read = operations.remove(after_append);
    operations.insert(append, read);
    assert!(check(&reordered).is_err());

    let mut bad_receiver = restore.clone();
    let tail = &mut bad_receiver.blocks[tail];
    let c::Operation::HostCall { arguments, .. } = &mut tail.instructions[after_append].operation
    else {
        unreachable!()
    };
    arguments[0] = tail.parameters[0].0;
    assert!(check(&bad_receiver).is_err());

    let mut bad_back_edge = restore.clone();
    let c::Terminator::Jump(edge) = &mut bad_back_edge.blocks[append_block].terminator else {
        unreachable!()
    };
    edge.arguments[3] = edge.arguments[2];
    assert!(check(&bad_back_edge).is_err());
    receipt
}
