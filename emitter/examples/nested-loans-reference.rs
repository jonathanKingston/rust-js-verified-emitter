//! Test the private projected loan with a caller-owned Core heap.
use core_ir::{ExecutionError, FunctionId, Operation, RecordAccess, Trap, Type, UInt, Value};
use std::{
    env, fs,
    io::{self, BufRead},
};

fn word(value: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: value.into(),
    }
}

fn main() {
    let arguments: Vec<_> = env::args().skip(1).collect();
    let [source, manifest] = arguments.as_slice() else {
        panic!("expected extracted LLBC and its unit manifest");
    };
    let unit = llbc_emit_js::compilation::compile(
        "llbc",
        &fs::read(source).unwrap(),
        &fs::read(manifest).unwrap(),
    )
    .unwrap();
    let instructions = |id: usize| {
        unit.functions()[id]
            .ir()
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
    };
    let private = instructions(0)
        .find_map(|inst| match inst.operation {
            Operation::Call { function, .. } => Some(function),
            _ => None,
        })
        .unwrap();
    for id in [1, private.0] {
        assert!(
            instructions(id)
                .any(|inst| matches!(inst.operation, Operation::RecordProject { field: 0, .. }))
        );
    }
    let [
        Type::RecordRef {
            record,
            access: RecordAccess::ReadWrite,
        },
        Type::UInt(UInt::U32),
    ] = unit.functions()[private.0].ir().parameters.as_slice()
    else {
        panic!("expected a private app loan and delta");
    };
    let Type::Record(child_record) = unit.records()[record.0].fields[0].ty else {
        panic!("expected a child record field");
    };
    println!(
        "{}",
        serde_json::json!({"privateFunction":private.0,"functionCount":unit.functions().len()})
    );
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut parts = line.split_whitespace().map(|value| value.parse().unwrap());
        let count = parts.next().unwrap();
        let delta = parts.next().unwrap();
        assert!(parts.next().is_none());
        let mut storage = unit.record_storage();
        let handle = storage
            .allocate(
                *record,
                vec![
                    Value::record(child_record, vec![word(count), Value::Bool(false)]),
                    Value::Bool(false),
                ],
                RecordAccess::ReadWrite,
            )
            .unwrap();
        let child = storage.project(&handle, 0).unwrap();
        let result = unit.execute_in_storage(
            private,
            &[Value::RecordRef(handle.clone()), word(delta)],
            10000,
            &mut storage,
        );
        for id in [FunctionId(0), FunctionId(1)] {
            assert_eq!(result, unit.execute(id, &[word(count), word(delta)], 10000));
        }
        assert!(child.aliases(&storage.project(&handle, 0).unwrap()));
        let Value::UInt {
            ty: UInt::U32,
            value: retained,
        } = storage.read_scalar(&child, 0).unwrap()
        else {
            unreachable!()
        };
        let Value::Bool(started) = storage.read_scalar(&child, 1).unwrap() else {
            unreachable!()
        };
        let Value::Bool(sibling) = storage.read_scalar(&handle, 1).unwrap() else {
            unreachable!()
        };
        let row = match result {
            Ok(Value::UInt {
                ty: UInt::U32,
                value: answer,
            }) => {
                serde_json::json!({"outcome":"ok","answer":answer,"count":retained,"started":started,"sibling":sibling})
            }
            Err(ExecutionError::Trap(Trap::Overflow)) => {
                serde_json::json!({"outcome":"panic","count":retained,"started":started,"sibling":sibling})
            }
            other => panic!("unexpected result {other:?}"),
        };
        println!("{row}");
    }
}
