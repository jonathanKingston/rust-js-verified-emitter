//! Core starts after the public structural guards. The script supplies the
//! actual input identities and checked leaf observations in source order.
use super::*;
use std::collections::VecDeque;

fn fixture() -> LiveUnit {
    let source = std::fs::read(std::env::var_os("LLBC_LIVE_PAYLOAD").unwrap()).unwrap();
    let manifest = json!({
        "roots": ["perimeter", "score", "pair", "reshape"],
        "exports": [
            {"name":"perimeter","function":0}, {"name":"score","function":1},
            {"name":"pair","function":2}, {"name":"reshape","function":3}
        ], "boundary": "checked_rust_scalars"
    });
    compile_live(&source, &serde_json::to_vec(&manifest).unwrap()).unwrap()
}

pub(super) fn word(n: u64) -> c::Value {
    c::Value::UInt {
        ty: c::UInt::U32,
        value: n,
    }
}

pub(super) enum Answer {
    Number(u64),
    Record(u64),
    Flag(bool),
    Fail,
}

struct Script<'a> {
    effects: &'a [Observation],
    contracts: &'a [c::HostCapability],
    steps: VecDeque<(u64, &'static str, Answer)>,
}

impl c::Host for Script<'_> {
    fn call(
        &mut self,
        cap: &c::HostCapability,
        args: &[c::Value],
    ) -> std::result::Result<c::Value, c::HostFailure> {
        let i = self.contracts.iter().position(|v| v == cap).unwrap();
        let role = match self.effects[i] {
            Observation::Tag(_) => "tag",
            Observation::Field { index: 0, .. } => "first",
            Observation::Field { index: 1, .. } => "second",
            _ => panic!("unexpected role"),
        };
        let [c::Value::WireRecord { token, .. }] = args else {
            panic!("expected one identity")
        };
        let (expected, label, answer) = self.steps.pop_front().unwrap();
        assert_eq!((*token, role), (expected, label));
        match answer {
            Answer::Record(token) => {
                let Type::WireRecord(record) = cap.result else {
                    panic!("expected record")
                };
                Ok(c::Value::WireRecord { record, token })
            }
            Answer::Number(n) => Ok(word(n)),
            Answer::Flag(v) => Ok(c::Value::Bool(v)),
            Answer::Fail => Err(c::HostFailure {
                message: "original".into(),
            }),
        }
    }
}

pub(super) fn run(
    view: &LiveUnit,
    root: usize,
    steps: Vec<(u64, &'static str, Answer)>,
) -> std::result::Result<c::Value, c::ExecutionError> {
    let core = &view.unit.core;
    let private = view.plan.roots[&root];
    let ([Type::WireRecord(record)], _) = core.signature(private).unwrap() else {
        panic!()
    };
    let input = c::Value::WireRecord {
        record: *record,
        token: 1,
    };
    let mut host = Script {
        effects: &view.plan.effects,
        contracts: core.host_capabilities(),
        steps: steps.into(),
    };
    let result = core.execute_with_host(
        private,
        &[input],
        5000,
        &mut core.record_storage(),
        &mut host,
    );
    assert!(host.steps.is_empty());
    result
}

#[test]
#[ignore = "requires retained LLBC_LIVE_PAYLOAD"]
fn discriminant_and_bound_local_have_distinct_read_sites() {
    use Answer::*;
    let view = fixture();
    assert_eq!(
        run(
            &view,
            0,
            vec![(1, "tag", Number(0)), (1, "first", Number(4))]
        ),
        Ok(word(8))
    );
    assert_eq!(run(&view, 0, vec![(1, "tag", Number(2))]), Ok(word(0)));
    assert_eq!(
        run(&view, 0, vec![(1, "tag", Number(3))]),
        Err(c::ExecutionError::Trap(c::Trap::Explicit))
    );
    assert!(matches!(
        run(
            &view,
            0,
            vec![(1, "tag", Number(0)), (1, "first", Number(1 << 32))]
        ),
        Err(c::ExecutionError::HostResultOutOfRange(_))
    ));
    assert!(
        matches!(run(&view, 0, vec![(1,"tag",Number(1)),(1,"first",Fail)]),
        Err(c::ExecutionError::HostFailure { error, .. }) if error.message == "original")
    );
}

#[test]
#[ignore = "requires retained LLBC_LIVE_PAYLOAD"]
fn nested_projection_returns_to_the_parent_after_a_match() {
    use Answer::*;
    let view = fixture();
    let result = run(
        &view,
        1,
        vec![
            (1, "tag", Number(0)),
            (1, "first", Record(2)),
            (2, "tag", Number(0)),
            (1, "second", Flag(true)),
            (1, "first", Record(3)),
            (3, "first", Number(19)),
        ],
    );
    assert_eq!(result, Ok(word(19)));
}

#[test]
#[ignore = "requires retained LLBC_LIVE_PAYLOAD"]
fn exact_roles_and_private_entry_witness_are_required() {
    let mut view = fixture();
    assert!(view.unit.emit().is_err());
    let i = view
        .plan
        .effects
        .iter()
        .position(|op| {
            matches!(op,
                Observation::Field { variant: Some(1), index: 0, parent }
                if view.unit.core.records()[parent.0].fields[1].name == "Rect"
            )
        })
        .unwrap();
    let op = &mut view.plan.effects[i];
    let saved = *op;
    let Observation::Field { index, .. } = op else {
        unreachable!()
    };
    *index = 1; // w and h have the same signature
    assert!(view.emit().is_err());
    view.plan.effects[i] = saved;
    view.emit().unwrap();
    view.plan.roots.remove(&0);
    assert!(view.emit().is_err());
}
