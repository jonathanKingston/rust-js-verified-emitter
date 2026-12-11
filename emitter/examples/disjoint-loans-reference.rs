//! Source-backed disjoint RW/RO diagnostic for the same nominal flat record.
//! Caller-owned storage and private entry inspection do not add a public ABI.
use core_ir::{ExecutionError, FunctionId, Operation, RecordAccess, Trap, Type, UInt, Value};
use std::{
    env, fs,
    io::{self, BufRead},
};
fn uint(value: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: value.into(),
    }
}
fn main() {
    let arguments: Vec<_> = env::args().collect();
    assert_eq!(arguments.len(), 3);
    let unit = llbc_emit_js::compilation::compile(
        "llbc",
        &fs::read(&arguments[1]).unwrap(),
        &fs::read(&arguments[2]).unwrap(),
    )
    .unwrap();
    let prepare = unit.functions()[0]
        .ir()
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .find_map(|i| {
            if let Operation::Call { function, .. } = i.operation {
                Some(function)
            } else {
                None
            }
        })
        .unwrap();
    let private = unit.functions()[prepare.0]
        .ir()
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .find_map(|i| {
            if let Operation::Call { function, .. } = i.operation {
                Some(function)
            } else {
                None
            }
        })
        .unwrap();
    let [
        Type::RecordRef {
            record,
            access: RecordAccess::ReadWrite,
        },
        Type::RecordRef {
            record: readonly_record,
            access: RecordAccess::ReadOnly,
        },
    ] = unit.functions()[private.0].ir().parameters.as_slice()
    else {
        panic!("expected private writable plus readonly records")
    };
    assert_eq!(record, readonly_record);
    assert_eq!(
        unit.records()[record.0]
            .fields
            .iter()
            .map(|f| f.ty)
            .collect::<Vec<_>>(),
        vec![Type::UInt(UInt::U32), Type::Bool]
    );
    println!(
        "{}",
        serde_json::json!({"privateFunction":private.0,"functionCount":unit.functions().len()})
    );
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut parts = line.split_whitespace().map(|v| v.parse::<u32>().unwrap());
        let value = parts.next().unwrap();
        let delta = parts.next().unwrap();
        assert!(parts.next().is_none());
        let mut storage = unit.record_storage();
        let handle = storage
            .allocate(
                *record,
                vec![uint(value), Value::Bool(false)],
                RecordAccess::ReadWrite,
            )
            .unwrap();
        let event = storage
            .allocate(
                *record,
                vec![uint(delta), Value::Bool(false)],
                RecordAccess::ReadWrite,
            )
            .unwrap();
        let result = unit.execute_in_storage(
            private,
            &[
                Value::RecordRef(handle.clone()),
                Value::RecordRef(event.shared()),
            ],
            10000,
            &mut storage,
        );
        let public = unit.execute(FunctionId(0), &[uint(value), uint(delta)], 10000);
        assert_eq!(result, public);
        let Value::Record(snapshot) = storage.snapshot(&handle).unwrap() else {
            unreachable!()
        };
        let [
            Value::UInt {
                ty: UInt::U32,
                value: retained,
            },
            Value::Bool(begun),
        ] = snapshot.fields()
        else {
            unreachable!()
        };
        let Value::Record(event_snapshot) = storage.snapshot(&event).unwrap() else {
            unreachable!()
        };
        let [
            Value::UInt {
                ty: UInt::U32,
                value: event_value,
            },
            Value::Bool(event_begun),
        ] = event_snapshot.fields()
        else {
            unreachable!()
        };
        let row = match result {
            Ok(Value::UInt {
                ty: UInt::U32,
                value: answer,
            }) => {
                serde_json::json!({"outcome":"ok","answer":answer,"value":retained,"begun":begun,"event":event_value,"eventBegun":event_begun})
            }
            Err(ExecutionError::Trap(Trap::Overflow)) => {
                serde_json::json!({"outcome":"panic","value":retained,"begun":begun,"event":event_value,"eventBegun":event_begun})
            }
            other => panic!("unexpected fixture result {other:?}"),
        };
        println!("{row}");
    }
}
