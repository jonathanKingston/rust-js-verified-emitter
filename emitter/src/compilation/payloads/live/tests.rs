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
    Signed(i32),
    Float(u64),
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
            Answer::Signed(n) => Ok(c::Value::I32(n)),
            Answer::Float(bits) => Ok(c::Value::F64(bits)),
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

#[test]
#[ignore = "requires the extracted numeric products"]
fn numeric_fields() {
    use Answer::*;
    let source = std::fs::read(std::env::var_os("LLBC_NUMERIC_PRODUCTS").unwrap()).unwrap();
    let roots = ["read", "floating", "point", "difference", "double"];
    let exports = roots
        .iter()
        .enumerate()
        .map(|(i, n)| json!({"name":n,"function":i}))
        .collect::<Vec<_>>();
    let manifest = serde_json::to_vec(
        &json!({"roots":roots,"exports":exports,"boundary":"checked_rust_scalars"}),
    )
    .unwrap();
    let view = compile_live_products(&source, &manifest).unwrap();
    // Other boundaries remain separate even for the same input.
    assert!(compile_live(&source, &manifest).is_err());
    assert!(compile(&source, &manifest).is_err());
    for x in [-0.0_f64, 0.0, f64::NAN, f64::MAX, f64::INFINITY, -1.75] {
        for y in [i32::MIN, -7, 0, 42, i32::MAX] {
            let f = || (1, "first", Float(x.to_bits()));
            let n = || (1, "second", Signed(y));
            assert_eq!(run(&view, 0, vec![n()]), Ok(c::Value::I32(y)));
            assert_eq!(run(&view, 1, vec![f()]), Ok(c::Value::F64(x.to_bits())));
            for (id, inputs, expected) in [
                (2, vec![f(), n()], x + f64::from(y)),
                (3, vec![n(), f()], f64::from(y) - x),
            ] {
                let c::Value::F64(bits) = run(&view, id, inputs).unwrap() else {
                    panic!()
                };
                assert!(
                    bits == expected.to_bits()
                        || (f64::from_bits(bits).is_nan() && expected.is_nan())
                );
            }
        }
    }
    assert_eq!(
        run(
            &view,
            4,
            vec![(1, "second", Signed(2)), (1, "second", Signed(11))]
        ),
        Ok(c::Value::I32(13))
    );
    assert!(
        run(
            &view,
            4,
            vec![(1, "second", Signed(i32::MAX)), (1, "second", Signed(1))]
        )
        .is_err()
    );
    assert!(run(&view, 0, vec![(1, "second", Number(1))]).is_err());
    assert!(run(&view, 1, vec![(1, "first", Signed(1))]).is_err());
    assert!(run(&view, 2, vec![(1, "first", Fail)]).is_err());
}

#[test]
#[ignore = "requires the extracted product operators"]
fn product_operators() {
    use Answer::*;
    let source = std::fs::read(std::env::var_os("LLBC_PRODUCT_OPERATORS").unwrap()).unwrap();
    let roots = ["scale", "reverse", "increment", "invert"];
    let exports = roots
        .iter()
        .enumerate()
        .map(|(i, name)| json!({"name":name, "function":i}))
        .collect::<Vec<_>>();
    let manifest = serde_json::to_vec(
        &json!({"roots":roots, "exports":exports, "boundary":"checked_rust_scalars"}),
    )
    .unwrap();
    let view = compile_live_products(&source, &manifest).unwrap();
    assert!(compile_live(&source, &manifest).is_err());
    assert!(compile(&source, &manifest).is_err());
    for x in [
        i32::MIN,
        -1073741824,
        -7,
        0,
        715827882,
        715827883,
        1073741824,
        i32::MAX,
    ] {
        for (i, expected) in [x.checked_mul(2), x.checked_mul(-3), x.checked_add(1)]
            .into_iter()
            .enumerate()
        {
            let actual = run(&view, i, vec![(1, "first", Signed(x))]);
            if let Some(v) = expected {
                assert_eq!(actual, Ok(c::Value::I32(v)));
            } else {
                assert_eq!(actual, Err(c::ExecutionError::Trap(c::Trap::Overflow)));
            }
        }
    }
    for flag in [true, false] {
        assert_eq!(
            run(&view, 3, vec![(1, "second", Flag(flag))]),
            Ok(c::Value::Bool(!flag))
        );
    }
    assert!(run(&view, 0, vec![(1, "first", Flag(false))]).is_err());
    assert!(run(&view, 3, vec![(1, "second", Signed(1))]).is_err());
    assert!(run(&view, 3, vec![(1, "second", Fail)]).is_err());
}
