//! Handbuilt typed Core versus private canonical-array Node control. No public Vec input ABI.
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};
fn function(element: VectorElement) -> Function {
    let ty = Type::Vector(element);
    Function {
        parameters: vec![ty],
        result: Type::UInt(UInt::Usize),
        blocks: vec![Block {
            parameters: vec![(ValueId(0), ty)],
            instructions: vec![Instruction {
                result: ValueId(1),
                operation: Operation::VectorLength(ValueId(0)),
            }],
            terminator: Terminator::Return(ValueId(1)),
        }],
    }
}
#[test]
fn private_length_is_exact_number_and_reads_native_length_without_helpers() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for (element, value, js) in [
            (VectorElement::Bool, Value::Bool(true), "true"),
            (
                VectorElement::UInt(UInt::U8),
                Value::UInt {
                    ty: UInt::U8,
                    value: 255,
                },
                "255",
            ),
            (
                VectorElement::UInt(UInt::U32),
                Value::UInt {
                    ty: UInt::U32,
                    value: u32::MAX.into(),
                },
                "0xffffffff",
            ),
            (
                VectorElement::UInt(UInt::Usize),
                Value::UInt {
                    ty: UInt::Usize,
                    value: 7,
                },
                "7",
            ),
            (VectorElement::String, Value::String("🦀".into()), "'🦀'"),
        ] {
            let checked = function(element).validate(profile).unwrap();
            let module = backend_js::lower_scalar_private(&checked).unwrap();
            let source = format!(
                "{}\nexport {{ {} as length }};",
                module.module.source(),
                module.entry_name
            );
            let expected = checked
                .execute(&[Value::vector(element, vec![value; 3])])
                .unwrap();
            assert_eq!(
                expected,
                Value::UInt {
                    ty: UInt::Usize,
                    value: 3
                }
            );
            let script = format!(
                "import assert from 'node:assert/strict';let s='';for await(const c of process.stdin)s+=c;const m=await import('data:text/javascript,'+encodeURIComponent(s));assert.equal(m.length([]),0);const v=[{js},{js},{js}];const N=Number,A=Array;try{{globalThis.Number=()=>{{throw Error('Number called')}};globalThis.Array=()=>{{throw Error('Array called')}};assert.equal(m.length(v),3);}}finally{{globalThis.Number=N;globalThis.Array=A;}}assert.equal(v.length,3);console.log('PRIVATE VECTOR LENGTH PASS');"
            );
            let mut child = Command::new("node")
                .args(["--input-type=module", "-e", &script])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            child
                .stdin
                .take()
                .unwrap()
                .write_all(source.as_bytes())
                .unwrap();
            let out = child.wait_with_output().unwrap();
            assert!(
                out.status.success(),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
            assert_eq!(out.stdout, b"PRIVATE VECTOR LENGTH PASS\n");
            assert!(out.stderr.is_empty());
            let unit = CompilationUnit::validate(
                vec![function(element)],
                vec![Export {
                    name: "length".into(),
                    function: FunctionId(0),
                }],
                Boundary::CheckedRustScalars,
                profile,
            )
            .unwrap();
            assert!(backend_js::lower_unit(&unit).is_err());
        }
    }
}

#[test]
fn nominal_record_vector_length_keeps_rows_unobserved_in_private_test_entry() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let element = VectorElement::Record(RecordId(0));
        let unit = CompilationUnit::validate_with_records(
            vec![
                function(element),
                Function {
                    parameters: vec![],
                    result: Type::UInt(UInt::Usize),
                    blocks: vec![Block {
                        parameters: vec![],
                        instructions: vec![
                            Instruction {
                                result: ValueId(0),
                                operation: Operation::VectorEmpty(element),
                            },
                            Instruction {
                                result: ValueId(1),
                                operation: Operation::Call {
                                    function: FunctionId(0),
                                    arguments: vec![ValueId(0)],
                                },
                            },
                        ],
                        terminator: Terminator::Return(ValueId(1)),
                    }],
                },
            ],
            vec![Export {
                name: "empty_length".into(),
                function: FunctionId(1),
            }],
            Boundary::CheckedRustScalars,
            profile,
            vec![RecordLayout {
                fields: vec![RecordField {
                    name: "id".into(),
                    ty: Type::UInt(UInt::U32),
                }],
            }],
        )
        .unwrap();
        let module = backend_js::lower_unit(&unit).unwrap();
        let names: Vec<_> = module
            .source()
            .split("function ")
            .skip(1)
            .filter_map(|part| {
                part.split_once('(')
                    .filter(|(_, rest)| !rest.starts_with(')'))
                    .map(|(name, _)| name)
            })
            .filter(|name| name.ends_with("_kernel"))
            .collect();
        assert_eq!(names.len(), 1);
        // Test-only exposure of a private canonical-array entry, never a public Vec ABI.
        let source = format!("{}\nexport {{ {} as inspect }};", module.source(), names[0]);
        let script = "import assert from'node:assert/strict';let s='';for await(const c of process.stdin)s+=c;const m=await import('data:text/javascript,'+encodeURIComponent(s));const row=[];Object.defineProperty(row,0,{get(){throw Error('field read')}});assert.equal(m.inspect([row,row,row]),3);assert.equal(m.inspect([]),0);console.log('RECORD VECTOR LENGTH PASS');";
        let mut child = Command::new("node")
            .args(["--input-type=module", "-e", script])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(source.as_bytes())
            .unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.stdout, b"RECORD VECTOR LENGTH PASS\n");
        assert!(out.stderr.is_empty());
    }
}
