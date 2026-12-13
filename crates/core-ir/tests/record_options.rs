use core_ir::{
    Block, BlockId, Boundary, CompilationUnit, Edge, Export, Function, FunctionId, Instruction,
    Operation, PointerWidth, RecordField, RecordId, RecordLayout, Terminator, Type, UInt, Value,
    ValueId,
    record_options::{Checked, Role},
};
const ID: RecordId = RecordId(0);
const INPUT: Type = Type::OptionalRecord(ID);
const WORD: Type = Type::UInt(UInt::U32);
fn word(value: u64) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value,
    }
}
fn step(id: usize, operation: Operation) -> Instruction {
    Instruction {
        result: ValueId(id),
        operation,
    }
}
fn root() -> Function {
    Function {
        parameters: vec![INPUT],
        result: WORD,
        blocks: vec![
            Block {
                parameters: vec![(ValueId(0), INPUT)],
                instructions: vec![],
                terminator: Terminator::MatchOptionalRecord {
                    option: ValueId(0),
                    some: Edge {
                        target: BlockId(2),
                        arguments: vec![],
                    },
                    none: Edge {
                        target: BlockId(1),
                        arguments: vec![ValueId(0)],
                    },
                },
            },
            Block {
                parameters: vec![(ValueId(1), INPUT)],
                instructions: vec![step(2, Operation::Literal(word(3)))],
                terminator: Terminator::Return(ValueId(2)),
            },
            Block {
                parameters: vec![(ValueId(3), Type::Record(ID))],
                instructions: vec![
                    step(
                        4,
                        Operation::RecordField {
                            record: ValueId(3),
                            field: 1,
                        },
                    ),
                    step(5, Operation::Copy(ValueId(4))),
                ],
                terminator: Terminator::Return(ValueId(5)),
            },
        ],
    }
}
fn unit(f: Function) -> CompilationUnit {
    CompilationUnit::validate_with_records(
        vec![f],
        vec![Export {
            name: "project".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        vec![RecordLayout {
            fields: vec![
                RecordField {
                    name: "other".into(),
                    ty: Type::Bool,
                },
                RecordField {
                    name: "number".into(),
                    ty: WORD,
                },
            ],
        }],
    )
    .unwrap()
}

#[test]
fn projection_uses_the_checked_field_and_only_the_selected_value() {
    let u = unit(root());
    let p = Checked::new(&u).unwrap();
    assert!(matches!(p.roles(),[Role::Project{record:ID,field:1,absent}] if *absent==word(3)));
    let run = |payload| {
        u.execute(
            FunctionId(0),
            &[Value::OptionalRecord {
                record: ID,
                payload,
            }],
            20,
        )
        .unwrap()
    };
    assert_eq!(run(None), word(3));
    for n in [0, 7, u32::MAX as u64] {
        let Value::Record(row) = Value::record(ID, vec![Value::Bool(true), word(n)]) else {
            unreachable!()
        };
        assert_eq!(run(Some(row)), word(n));
    }
}

#[test]
fn even_a_dead_second_read_blocks_projection_fusion() {
    let mut f = root();
    f.blocks[2].instructions.push(step(
        6,
        Operation::RecordField {
            record: ValueId(3),
            field: 0,
        },
    ));
    assert!(Checked::new(&unit(f)).is_err());
}

#[test]
fn a_different_return_cannot_borrow_the_field_schedule() {
    let mut f = root();
    f.blocks[2].instructions[1].operation = Operation::Literal(word(9));
    assert!(Checked::new(&unit(f)).is_err());
}

#[test]
fn optional_inputs_cannot_escape_as_fresh_results() {
    let f = Function {
        parameters: vec![INPUT],
        result: INPUT,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), INPUT)],
            instructions: vec![],
            terminator: Terminator::Return(ValueId(0)),
        }],
    };
    assert!(Checked::new(&unit(f)).is_err());
}

#[test]
fn only_the_constructor_receives_output_authority() {
    let f = Function {
        parameters: vec![Type::Bool, WORD],
        result: INPUT,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), Type::Bool), (ValueId(1), WORD)],
            instructions: vec![
                step(
                    2,
                    Operation::Record {
                        record: ID,
                        fields: vec![ValueId(0), ValueId(1)],
                    },
                ),
                step(3, Operation::OptionalRecordSome(ValueId(2))),
            ],
            terminator: Terminator::Return(ValueId(3)),
        }],
    };
    let u = unit(f);
    assert!(matches!(
        Checked::new(&u).unwrap().roles(),
        [Role::Construct(ID)]
    ));
    let args = [Value::Bool(false), word(92)];
    let Value::OptionalRecord {
        payload: Some(row), ..
    } = u.execute(FunctionId(0), &args, 8).unwrap()
    else {
        unreachable!()
    };
    assert_eq!(row.fields(), args);
}
