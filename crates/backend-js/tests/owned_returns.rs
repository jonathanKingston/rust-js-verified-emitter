//! Output codecs for validated Core. Nonempty row injection is TEST ONLY:
//! Core currently constructs only empty vectors; this adds no public input ABI.
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};
fn v(n: usize) -> ValueId {
    ValueId(n)
}
fn ins(n: usize, operation: Operation) -> Instruction {
    Instruction {
        result: v(n),
        operation,
    }
}
fn block(
    parameters: Vec<(ValueId, Type)>,
    instructions: Vec<Instruction>,
    terminator: Terminator,
) -> Block {
    Block {
        parameters,
        instructions,
        terminator,
    }
}
fn export(name: &str, function: usize) -> Export {
    Export {
        name: name.into(),
        function: FunctionId(function),
    }
}
fn unit(
    functions: Vec<Function>,
    exports: Vec<Export>,
    profile: PointerWidth,
    records: Vec<RecordLayout>,
    enums: Vec<EnumLayout>,
) -> CompilationUnit {
    CompilationUnit::validate_with_layouts(
        functions,
        exports,
        Boundary::CheckedRustScalars,
        profile,
        records,
        enums,
    )
    .unwrap()
}
fn node(source: &str, checks: &str) {
    let script = format!(
        "import assert from'node:assert/strict';let s='';for await(const c of process.stdin)s+=c;const m=await import('data:text/javascript,'+encodeURIComponent(s));{checks};console.log('OWNED RETURN CODEC PASS');"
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
    let result = child.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, b"OWNED RETURN CODEC PASS\n");
    assert!(
        result.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
fn field(name: &str, ty: Type) -> RecordField {
    RecordField {
        name: name.into(),
        ty,
    }
}
fn layouts() -> Vec<RecordLayout> {
    vec![
        RecordLayout {
            fields: vec![
                field("id", Type::UInt(UInt::U32)),
                field("done", Type::Bool),
                field("title", Type::String),
                field("state", Type::Enum(EnumId(0))),
                field("wide", Type::UInt(UInt::Usize)),
            ],
        },
        RecordLayout {
            fields: vec![
                field("tasks", Type::Vector(VectorElement::Record(RecordId(0)))),
                field("direct", Type::Record(RecordId(0))),
                field("flags", Type::Vector(VectorElement::Bool)),
                field("numbers", Type::Vector(VectorElement::UInt(UInt::Usize))),
                field("titles", Type::Vector(VectorElement::String)),
            ],
        },
    ]
}
fn program() -> Vec<Function> {
    vec![
        Function {
            parameters: vec![],
            result: Type::Record(RecordId(1)),
            blocks: vec![block(
                vec![],
                vec![
                    ins(
                        0,
                        Operation::Literal(Value::UInt {
                            ty: UInt::U32,
                            value: 1,
                        }),
                    ),
                    ins(1, Operation::Literal(Value::Bool(true))),
                    ins(2, Operation::Literal(Value::Str("root".into()))),
                    ins(3, Operation::StringFromStr(v(2))),
                    ins(
                        4,
                        Operation::EnumConstruct {
                            layout: EnumId(0),
                            discriminant: 7,
                        },
                    ),
                    ins(
                        5,
                        Operation::Literal(Value::UInt {
                            ty: UInt::Usize,
                            value: 0,
                        }),
                    ),
                    ins(
                        6,
                        Operation::Record {
                            record: RecordId(0),
                            fields: vec![v(0), v(1), v(3), v(4), v(5)],
                        },
                    ),
                    ins(
                        7,
                        Operation::VectorEmpty(VectorElement::Record(RecordId(0))),
                    ),
                    ins(8, Operation::VectorEmpty(VectorElement::Bool)),
                    ins(9, Operation::VectorEmpty(VectorElement::UInt(UInt::Usize))),
                    ins(10, Operation::VectorEmpty(VectorElement::String)),
                    ins(
                        11,
                        Operation::Record {
                            record: RecordId(1),
                            fields: vec![v(7), v(6), v(8), v(9), v(10)],
                        },
                    ),
                ],
                Terminator::Return(v(11)),
            )],
        },
        Function {
            parameters: vec![Type::Record(RecordId(1))],
            result: Type::Record(RecordId(1)),
            blocks: vec![block(
                vec![(v(0), Type::Record(RecordId(1)))],
                vec![ins(1, Operation::Copy(v(0)))],
                Terminator::Return(v(1)),
            )],
        },
    ]
}
fn schemas() -> Vec<EnumLayout> {
    vec![EnumLayout {
        discriminants: vec![0, 7, u32::MAX],
    }]
}
fn fixture(profile: PointerWidth) -> CompilationUnit {
    unit(
        program(),
        vec![export("output", 0)],
        profile,
        layouts(),
        schemas(),
    )
}
#[test]
fn genuine_empty_vector_record_returns_and_enum_fields_have_owned_named_shape() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let u = fixture(profile);
        assert!(matches!(
            u.execute(FunctionId(0), &[], 100),
            Ok(Value::Record(_))
        ));
        let module = backend_js::lower_unit(&u).unwrap();
        assert!(
            !module
                .source()
                .lines()
                .any(|line| line.starts_with("import "))
        );
        node(
            module.source(),
            "const a=m.output(),b=m.output();assert.deepEqual(a,{tasks:[],direct:{id:1,done:true,title:'root',state:7,wide:0},flags:[],numbers:[],titles:[]});assert.notEqual(a,b);for(const key of ['tasks','flags','numbers','titles','direct'])assert.notEqual(a[key],b[key]);",
        );
    }
}
fn trusted_core_group(profile: PointerWidth) -> Value {
    let wide = if profile == PointerWidth::Bits64 {
        u64::MAX
    } else {
        u32::MAX.into()
    };
    let a = Value::record(
        RecordId(0),
        vec![
            Value::UInt {
                ty: UInt::U32,
                value: 1,
            },
            Value::Bool(true),
            Value::String("A🦀".into()),
            Value::Enum {
                layout: EnumId(0),
                discriminant: 7,
            },
            Value::UInt {
                ty: UInt::Usize,
                value: 0,
            },
        ],
    );
    let b = Value::record(
        RecordId(0),
        vec![
            Value::UInt {
                ty: UInt::U32,
                value: u32::MAX.into(),
            },
            Value::Bool(false),
            Value::String("\0<tag>\"".into()),
            Value::Enum {
                layout: EnumId(0),
                discriminant: u32::MAX,
            },
            Value::UInt {
                ty: UInt::Usize,
                value: wide,
            },
        ],
    );
    Value::record(
        RecordId(1),
        vec![
            Value::vector(VectorElement::Record(RecordId(0)), vec![b, a.clone()]),
            a,
            Value::vector(
                VectorElement::Bool,
                vec![Value::Bool(true), Value::Bool(false), Value::Bool(true)],
            ),
            Value::vector(
                VectorElement::UInt(UInt::Usize),
                vec![
                    Value::UInt {
                        ty: UInt::Usize,
                        value: 0,
                    },
                    Value::UInt {
                        ty: UInt::Usize,
                        value: wide,
                    },
                ],
            ),
            Value::vector(
                VectorElement::String,
                vec![
                    Value::String("".into()),
                    Value::String("🦀".into()),
                    Value::String("\0<tag>".into()),
                ],
            ),
        ],
    )
}
#[test]
fn trusted_nonempty_internal_rows_convert_in_order_freshly_without_overridable_helpers() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let u = fixture(profile);
        let value = trusted_core_group(profile);
        assert_eq!(
            u.execute(FunctionId(1), std::slice::from_ref(&value), 100)
                .unwrap(),
            value
        );
        let module = backend_js::lower_unit(&u).unwrap();
        let kernels: Vec<_> = module
            .source()
            .lines()
            .filter_map(|line| {
                line.trim_start()
                    .strip_prefix("function ")?
                    .split_once('(')
                    .map(|(name, _)| name)
            })
            .filter(|name| name.ends_with("_block"))
            .collect();
        assert_eq!(kernels.len(), 2);
        // Override only this TEST module's first private kernel. The original module
        // exposes no setter/row argument; actual Core still only constructs empty Vec.
        let source = format!(
            "{}\nexport function injectTrustedRows(rows){{{}=()=>rows;}}",
            module.source(),
            kernels[0]
        );
        let wide = if profile == PointerWidth::Bits64 {
            "18446744073709551615n"
        } else {
            "4294967295"
        };
        let numbers = if profile == PointerWidth::Bits64 {
            "[-0,9007199254740991,9007199254740992n,18446744073709551615n]"
        } else {
            "[-0,4294967295]"
        };
        node(
            &source,
            &format!(
                r#"
   const wide={wide},numbers={numbers},a=[1,true,'A🦀',7,-0],b=[0xffffffff,false,'\0<tag>"',0xffffffff,wide];
   const rows=[[b,a],a,[true,false,true],numbers,['','🦀','\0<tag>']];m.injectTrustedRows(rows);
   const expected={{tasks:[{{id:0xffffffff,done:false,title:'\0<tag>"',state:0xffffffff,wide}},{{id:1,done:true,title:'A🦀',state:7,wide:-0}}],direct:{{id:1,done:true,title:'A🦀',state:7,wide:-0}},flags:[true,false,true],numbers,titles:['','🦀','\0<tag>']}};
   let first;const A=Array,N=Number,S=String,O=Object,map=A.prototype.map,iterator=A.prototype[Symbol.iterator];
   const poison=new Proxy(function(){{}},{{apply(){{throw Error('overridable helper called');}},construct(){{throw Error('overridable constructor called');}},get(){{throw Error('overridable global member called');}}}});
   try{{globalThis.Array=poison;globalThis.Number=poison;globalThis.String=poison;globalThis.Object=poison;A.prototype.map=()=>{{throw Error('map called');}};A.prototype[Symbol.iterator]=()=>{{throw Error('iterator called');}};first=m.output();}}finally{{globalThis.Array=A;globalThis.Number=N;globalThis.String=S;globalThis.Object=O;A.prototype.map=map;A.prototype[Symbol.iterator]=iterator;}}
   const second=m.output();assert.deepEqual(first,expected);assert.deepEqual(second,expected);assert(Object.is(first.numbers[0],-0));assert(Object.is(first.direct.wide,-0));
   assert.notEqual(first,second);assert.notEqual(first.tasks,rows[0]);assert.notEqual(first.tasks[1],first.direct);assert.notEqual(first.tasks[1],a);assert.notEqual(first.numbers,numbers);
   first.tasks[0].title='changed';first.direct.id=99;first.flags.push(false);first.numbers[0]=123;assert.deepEqual(second,expected);assert.equal(rows[0][0][2],'\0<tag>"');assert.deepEqual(m.output(),expected);
  "#
            ),
        );
    }
}
#[test]
fn top_level_owned_vectors_and_enum_results_work_but_inputs_remain_refused() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for element in [
            VectorElement::Bool,
            VectorElement::UInt(UInt::U8),
            VectorElement::UInt(UInt::U32),
            VectorElement::UInt(UInt::Usize),
            VectorElement::String,
            VectorElement::Record(RecordId(0)),
        ] {
            let f = Function {
                parameters: vec![],
                result: Type::Vector(element),
                blocks: vec![block(
                    vec![],
                    vec![ins(0, Operation::VectorEmpty(element))],
                    Terminator::Return(v(0)),
                )],
            };
            let records = if matches!(element, VectorElement::Record(_)) {
                layouts()
            } else {
                vec![]
            };
            let u = unit(
                vec![f],
                vec![export("output", 0)],
                profile,
                records,
                schemas(),
            );
            let module = backend_js::lower_unit(&u).unwrap();
            node(
                module.source(),
                "assert.deepEqual(m.output(),[]);assert.notEqual(m.output(),m.output());",
            );
        }
        let f = Function {
            parameters: vec![],
            result: Type::Enum(EnumId(0)),
            blocks: vec![block(
                vec![],
                vec![ins(
                    0,
                    Operation::EnumConstruct {
                        layout: EnumId(0),
                        discriminant: u32::MAX,
                    },
                )],
                Terminator::Return(v(0)),
            )],
        };
        let u = unit(
            vec![f],
            vec![export("output", 0)],
            profile,
            vec![],
            schemas(),
        );
        node(
            backend_js::lower_unit(&u).unwrap().source(),
            "assert.equal(m.output(),0xffffffff);assert.equal(typeof m.output(),'number');",
        );
        for ty in [
            Type::Vector(VectorElement::Bool),
            Type::Enum(EnumId(0)),
            Type::Str,
            Type::String,
        ] {
            let f = Function {
                parameters: vec![ty],
                result: Type::Unit,
                blocks: vec![block(
                    vec![(v(0), ty)],
                    vec![ins(1, Operation::Literal(Value::Unit))],
                    Terminator::Return(v(1)),
                )],
            };
            let u = unit(
                vec![f],
                vec![export("forbidden", 0)],
                profile,
                vec![],
                schemas(),
            );
            assert_eq!(
                backend_js::lower_unit(&u).unwrap_err(),
                backend_js::LoweringError::UnsupportedSignature
            );
        }
    }
}

#[test]
fn optional_u32_materializes_in_owned_nested_public_record() {
    let u32_ty = Type::UInt(UInt::U32);
    let editing = Type::OptionalU32;
    let app = RecordId(0);
    let model = RecordId(1);
    let tasks = VectorElement::Record(RecordId(2));
    let listeners = VectorElement::Record(RecordId(3));
    let filter = EnumId(0);
    let layouts = vec![
        RecordLayout {
            fields: vec![
                field("model", Type::Record(model)),
                field("editing", editing),
                field("listeners", Type::Vector(listeners)),
            ],
        },
        RecordLayout {
            fields: vec![
                field("tasks", Type::Vector(tasks)),
                field("next_id", u32_ty),
                field("filter", Type::Enum(filter)),
            ],
        },
        RecordLayout {
            fields: vec![
                field("id", u32_ty),
                field("done", Type::Bool),
                field("title", Type::String),
            ],
        },
        RecordLayout {
            fields: vec![field("raw", u32_ty)],
        },
    ];
    let function = Function {
        parameters: vec![u32_ty, Type::Bool],
        result: Type::Record(app),
        blocks: vec![
            block(
                vec![(v(0), u32_ty), (v(1), Type::Bool)],
                vec![
                    ins(2, Operation::OptionalU32Some(v(0))),
                    ins(3, Operation::OptionalU32None),
                ],
                Terminator::Branch {
                    condition: v(1),
                    yes: Edge {
                        target: BlockId(1),
                        arguments: vec![v(2)],
                    },
                    no: Edge {
                        target: BlockId(1),
                        arguments: vec![v(3)],
                    },
                },
            ),
            block(
                vec![(v(4), editing)],
                vec![
                    ins(5, Operation::VectorEmpty(tasks)),
                    ins(
                        6,
                        Operation::Literal(Value::UInt {
                            ty: UInt::U32,
                            value: 1,
                        }),
                    ),
                    ins(
                        7,
                        Operation::EnumConstruct {
                            layout: filter,
                            discriminant: 2,
                        },
                    ),
                    ins(
                        8,
                        Operation::Record {
                            record: model,
                            fields: vec![v(5), v(6), v(7)],
                        },
                    ),
                    ins(9, Operation::VectorEmpty(listeners)),
                    ins(
                        10,
                        Operation::Record {
                            record: app,
                            fields: vec![v(8), v(4), v(9)],
                        },
                    ),
                    ins(
                        11,
                        Operation::RecordAllocate {
                            value: v(10),
                            access: RecordAccess::ReadWrite,
                        },
                    ),
                    ins(12, Operation::RecordSnapshot(v(11))),
                ],
                Terminator::Return(v(12)),
            ),
        ],
    };
    let unit = unit(
        vec![function],
        vec![export("app_fixture", 0)],
        PointerWidth::Bits64,
        layouts,
        vec![EnumLayout {
            discriminants: vec![0, 1, 2],
        }],
    );
    for (number, present, expected) in [
        (0, false, None),
        (0, true, Some(0)),
        (u32::MAX, true, Some(u32::MAX)),
    ] {
        let output = unit
            .execute(
                FunctionId(0),
                &[
                    Value::UInt {
                        ty: UInt::U32,
                        value: number.into(),
                    },
                    Value::Bool(present),
                ],
                100,
            )
            .unwrap();
        let Value::Record(output) = output else {
            panic!("expected App-like record");
        };
        assert_eq!(output.fields()[1], Value::OptionalU32(expected));
    }
    let module = backend_js::lower_unit(&unit).unwrap();
    node(
        module.source(),
        r#"
        for (const [value, present, edit] of [
            [0, false, null], [0, true, {value: 0}], [4294967295, true, {value: 4294967295}]
        ]) {
            const result = m.app_fixture(value, present);
            assert.deepEqual(result, {model:{tasks:[], next_id:1, filter:2}, editing:edit, listeners:[]});
            assert.deepEqual(Object.keys(result), ['model','editing','listeners']);
            assert.deepEqual(Object.keys(result.model), ['tasks','next_id','filter']);
            assert.equal(Object.getPrototypeOf(result), Object.prototype);
            assert.equal(Object.isFrozen(result), false);
            if (edit !== null) {
                assert.equal(Object.getPrototypeOf(result.editing), Object.prototype);
                assert.deepEqual(Object.getOwnPropertyDescriptor(result.editing, 'value'), {
                    value, writable:true, enumerable:true, configurable:true
                });
                result.editing.value = 17;
                assert.deepEqual(m.app_fixture(value, present).editing, edit);
            }
        }
        for (const value of [false, 0n, 4294967296, -1]) {
            assert.throws(() => m.app_fixture(value, true), {name:'RangeError', message:'Expected a Rust u32'});
        }
    "#,
    );
}

#[test]
fn optional_u32_does_not_admit_direct_public_values() {
    let input = Function {
        parameters: vec![Type::OptionalU32],
        result: Type::Unit,
        blocks: vec![block(
            vec![(v(0), Type::OptionalU32)],
            vec![ins(1, Operation::Literal(Value::Unit))],
            Terminator::Return(v(1)),
        )],
    };
    let output = Function {
        parameters: vec![],
        result: Type::OptionalU32,
        blocks: vec![block(
            vec![],
            vec![ins(0, Operation::OptionalU32None)],
            Terminator::Return(v(0)),
        )],
    };
    for function in [input, output] {
        let unit = unit(
            vec![function],
            vec![export("restricted", 0)],
            PointerWidth::Bits64,
            vec![],
            vec![],
        );
        assert_eq!(
            backend_js::lower_unit(&unit).unwrap_err(),
            backend_js::LoweringError::UnsupportedSignature
        );
    }
}
