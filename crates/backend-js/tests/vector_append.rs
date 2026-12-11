//! Core and AST lowering preserve immutable input snapshots at private boundaries.
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
    sync::Arc,
};

fn append_function(element: VectorElement, argument: Type) -> Function {
    let vector = Type::Vector(element);
    Function {
        parameters: vec![vector, argument],
        result: vector,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), vector), (ValueId(1), argument)],
            instructions: vec![Instruction {
                result: ValueId(2),
                operation: Operation::VectorAppend {
                    vector: ValueId(0),
                    value: ValueId(1),
                },
            }],
            terminator: Terminator::Return(ValueId(2)),
        }],
    }
}

#[test]
fn owned_append_retains_snapshot_and_public_vector_inputs_remain_refused() {
    for (profile, capacity_trap) in [PointerWidth::Bits32, PointerWidth::Bits64]
        .into_iter()
        .flat_map(|profile| [false, true].map(|capacity_trap| (profile, capacity_trap)))
    {
        let element = VectorElement::UInt(UInt::U32);
        let mut ir = append_function(element, element.ty());
        if capacity_trap {
            ir.blocks[0].instructions[0].operation = Operation::VectorAppendWithCapacityTrap {
                vector: ValueId(0),
                value: ValueId(1),
            };
        }
        let function = ir.clone().validate(profile).unwrap();
        let n = |value| Value::UInt {
            ty: UInt::U32,
            value,
        };
        let before = Value::vector(element, vec![n(0), n(1), n(u32::MAX.into())]);
        let after = function.execute(&[before.clone(), n(7)]).unwrap();
        assert_eq!(
            before,
            Value::vector(element, vec![n(0), n(1), n(u32::MAX.into())])
        );
        assert_eq!(
            after,
            Value::vector(element, vec![n(0), n(1), n(u32::MAX.into()), n(7)])
        );
        let Value::Vector { elements: old, .. } = before else {
            unreachable!()
        };
        let Value::Vector { elements: new, .. } = after else {
            unreachable!()
        };
        assert!(!Arc::ptr_eq(&old, &new));

        let private = backend_js::lower_scalar_private(&function).unwrap();
        let source = format!(
            "{}\nexport {{ {} as append }};",
            private.module.source(),
            private.entry_name
        );
        let controls = r#"
            import assert from 'node:assert/strict';
            let source = '';
            for await (const chunk of process.stdin) source += chunk;
            const {append} = await import('data:text/javascript,' + encodeURIComponent(source));
            const before = Object.freeze([0, 1, 0xffffffff]);
            const first = append(before, 7);
            assert.deepEqual(first,[0,1,0xffffffff,7]);
            assert.deepEqual(before,[0,1,0xffffffff]);
            assert.deepEqual(append(Object.freeze([]), 99),[99]);
            assert.notEqual(first, append(before,7));
            // A synthetic trusted physical length covers the rejection before
            // traversal. No fixture allocates 2^32-1 Rust elements.
            const full = Object.freeze(new Array(0xffffffff));
            if (process.argv[1] === 'native') {
                let observed;
                try {
                    new Array(0xffffffff).push(1);
                } catch (error) {
                    observed = error;
                }
                assert(observed instanceof RangeError);
                assert.throws(() => append(full, 1), {
                    name: observed.name, message: observed.message
                });
                assert.equal(Object.hasOwn(full, '4294967295'), false);
            } else {
                assert.throws(() => append(full, 1), {name:'Error', message:'Rust panic'});
            }
        "#;
        let mut node = Command::new("node")
            .args([
                "--input-type=module",
                "--eval",
                controls,
                if capacity_trap { "native" } else { "rust" },
            ])
            .stdin(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        node.stdin
            .take()
            .unwrap()
            .write_all(source.as_bytes())
            .unwrap();
        let node = node.wait_with_output().unwrap();
        assert!(
            node.status.success(),
            "{}",
            String::from_utf8_lossy(&node.stderr)
        );

        let unit = CompilationUnit::validate(
            vec![ir],
            vec![Export {
                name: "append".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
        )
        .unwrap();
        assert_eq!(
            backend_js::lower_unit(&unit).unwrap_err(),
            backend_js::LoweringError::UnsupportedSignature
        );
    }
}

#[test]
fn append_requires_the_exact_element_type_including_nominal_records() {
    let words = VectorElement::UInt(UInt::U32);
    assert!(matches!(
        append_function(words, Type::Bool).validate(PointerWidth::Bits64),
        Err(ValidationError::TypeMismatch {
            value: ValueId(1),
            ..
        })
    ));
    let records = vec![RecordLayout { fields: vec![] }; 2];
    let element = VectorElement::Record(RecordId(0));
    let unit = |argument| {
        CompilationUnit::validate_with_records(
            vec![append_function(element, argument)],
            vec![Export {
                name: "core_append".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            PointerWidth::Bits64,
            records.clone(),
        )
    };
    let good = unit(Type::Record(RecordId(0))).unwrap();
    let item = Value::record(RecordId(0), vec![]);
    assert_eq!(
        good.execute(
            FunctionId(0),
            &[Value::vector(element, vec![]), item.clone()],
            16
        ),
        Ok(Value::vector(element, vec![item]))
    );
    assert!(matches!(
        unit(Type::Record(RecordId(1))),
        Err(UnitError::Function {
            error: ValidationError::TypeMismatch {
                value: ValueId(1),
                ..
            },
            ..
        })
    ));
}

#[test]
fn an_owned_record_vector_is_constructed_and_converted_to_its_declared_shape() {
    let word = Type::UInt(UInt::U32);
    let item = RecordId(0);
    let element = VectorElement::Record(item);
    let vector = Type::Vector(element);
    let function = Function {
        parameters: vec![word, word],
        result: vector,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), word), (ValueId(1), word)],
            instructions: [
                Operation::Record {
                    record: item,
                    fields: vec![ValueId(0)],
                },
                Operation::Record {
                    record: item,
                    fields: vec![ValueId(1)],
                },
                Operation::VectorEmpty(element),
                Operation::VectorAppend {
                    vector: ValueId(4),
                    value: ValueId(2),
                },
                Operation::VectorAppend {
                    vector: ValueId(5),
                    value: ValueId(3),
                },
            ]
            .into_iter()
            .enumerate()
            .map(|(index, operation)| Instruction {
                result: ValueId(index + 2),
                operation,
            })
            .collect(),
            terminator: Terminator::Return(ValueId(6)),
        }],
    };
    let unit = CompilationUnit::validate_with_records(
        vec![function],
        vec![Export {
            name: "append_pair".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        vec![RecordLayout {
            fields: vec![RecordField {
                name: "word".into(),
                ty: word,
            }],
        }],
    )
    .unwrap();
    let number = |value| Value::UInt {
        ty: UInt::U32,
        value,
    };
    assert_eq!(
        unit.execute(FunctionId(0), &[number(18), number(1)], 16),
        Ok(Value::vector(
            element,
            vec![
                Value::record(item, vec![number(18)]),
                Value::record(item, vec![number(1)])
            ]
        ))
    );
    let generated = backend_js::lower_unit(&unit).unwrap();
    let mut child = Command::new("node")
        .args([
            "--input-type=module",
            "--eval",
            r#"
                import assert from 'node:assert/strict';
                let source = '';
                for await (const chunk of process.stdin) source += chunk;
                const {append_pair} = await import('data:text/javascript,' + encodeURIComponent(source));
                assert.deepEqual(append_pair(18, 1), [{word: 18}, {word: 1}]);
            "#,
        ])
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(generated.source().as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}
