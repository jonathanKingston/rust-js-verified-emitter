//! Handbuilt Core / native JS evidence only. The analysis/native bridge is open.
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};
fn v(n: usize) -> ValueId {
    ValueId(n)
}
fn u() -> Type {
    Type::UInt(UInt::U32)
}
fn z() -> Type {
    Type::UInt(UInt::Usize)
}
fn ins(n: usize, operation: Operation) -> Instruction {
    Instruction {
        result: v(n),
        operation,
    }
}
fn edge(target: usize, ids: &[usize]) -> Edge {
    Edge {
        target: BlockId(target),
        arguments: ids.iter().map(|&n| v(n)).collect(),
    }
}
fn cast(result: usize, value: usize) -> Instruction {
    ins(
        result,
        Operation::Cast {
            value: v(value),
            target: UInt::Usize,
        },
    )
}
fn fixture(mode: &str) -> Vec<Function> {
    let wide = mode == "wide";
    let index = if wide { z() } else { u() };
    let mut entry = vec![ins(5, Operation::Copy(v(0)))];
    entry.push(if wide {
        ins(6, Operation::Copy(v(2)))
    } else {
        cast(6, 2)
    });
    entry.extend([
        ins(7, Operation::ByteSliceLength(v(5))),
        ins(
            8,
            Operation::Compare {
                ty: z(),
                op: if mode == "lessEqual" {
                    Comparison::LessEqual
                } else {
                    Comparison::Less
                },
                left: v(6),
                right: v(7),
            },
        ),
    ]);
    let mut get = vec![ins(
        25,
        Operation::Copy(v(if mode == "otherIndex" { 23 } else { 21 })),
    )];
    get.push(if wide {
        ins(26, Operation::Copy(v(25)))
    } else {
        cast(26, 25)
    });
    get.push(ins(
        27,
        Operation::Copy(v(if mode == "otherView" { 22 } else { 20 })),
    ));
    match mode {
        "call" => get.push(ins(
            29,
            Operation::Call {
                function: FunctionId(1),
                arguments: vec![],
            },
        )),
        "length" => get.push(ins(29, Operation::ByteSliceLength(v(20)))),
        "narrow" => {
            get.push(ins(
                29,
                Operation::Cast {
                    value: v(26),
                    target: UInt::U8,
                },
            ));
        }
        _ => {}
    }
    get.push(ins(
        28,
        Operation::ByteSliceGet {
            slice: v(27),
            index: v(26),
        },
    ));
    let mut blocks = vec![
        Block {
            parameters: vec![
                (v(0), Type::ByteSlice),
                (v(1), Type::ByteSlice),
                (v(2), index),
                (v(3), index),
                (v(4), Type::Bool),
            ],
            instructions: entry,
            terminator: Terminator::Branch {
                condition: v(8),
                yes: edge(
                    if mode == "falseEdge" { 3 } else { 1 },
                    if mode == "falseEdge" {
                        &[]
                    } else {
                        &[2, 0, 1, 3, 4]
                    },
                ),
                no: edge(
                    if mode == "falseEdge" { 1 } else { 3 },
                    if mode == "falseEdge" {
                        &[2, 0, 1, 3, 4]
                    } else {
                        &[]
                    },
                ),
            },
        },
        Block {
            parameters: vec![
                (v(10), index),
                (v(11), Type::ByteSlice),
                (v(12), Type::ByteSlice),
                (v(13), index),
                (v(14), Type::Bool),
            ],
            instructions: vec![ins(15, Operation::Copy(v(11)))],
            terminator: Terminator::Jump(edge(2, &[15, 10, 12, 13, 14])),
        },
        Block {
            parameters: vec![
                (v(20), Type::ByteSlice),
                (v(21), index),
                (v(22), Type::ByteSlice),
                (v(23), index),
                (v(24), Type::Bool),
            ],
            instructions: get,
            terminator: Terminator::Return(v(28)),
        },
        Block {
            parameters: vec![],
            instructions: vec![ins(
                30,
                Operation::Literal(Value::UInt {
                    ty: UInt::U8,
                    value: 0,
                }),
            )],
            terminator: Terminator::Return(v(30)),
        },
    ];
    if mode == "join" || mode == "duplicateEdges" {
        blocks.push(Block {
            parameters: vec![
                (v(40), Type::ByteSlice),
                (v(41), index),
                (v(42), Type::ByteSlice),
                (v(43), index),
                (v(44), Type::Bool),
            ],
            instructions: vec![],
            terminator: Terminator::Jump(edge(2, &[40, 41, 42, 43, 44])),
        });
        if mode == "duplicateEdges" {
            blocks[1].terminator = Terminator::Branch {
                condition: v(14),
                yes: edge(2, &[15, 10, 12, 13, 14]),
                no: edge(2, &[15, 10, 12, 13, 14]),
            };
        }
    }
    if mode == "replacedEdgeIndex" {
        blocks[1].terminator = Terminator::Jump(edge(2, &[15, 13, 12, 10, 14]));
    }
    let main = Function {
        parameters: vec![Type::ByteSlice, Type::ByteSlice, index, index, Type::Bool],
        result: Type::UInt(UInt::U8),
        blocks,
    };
    let helper = Function {
        parameters: vec![],
        result: Type::Unit,
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![ins(0, Operation::Literal(Value::Unit))],
            terminator: Terminator::Return(v(0)),
        }],
    };
    vec![main, helper]
}
fn unit(mode: &str, profile: PointerWidth) -> CompilationUnit {
    CompilationUnit::validate(
        fixture(mode),
        vec![Export {
            name: "read".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        profile,
    )
    .unwrap()
}
fn node(source: &str, checks: &str) {
    let script = format!(
        "import assert from'node:assert/strict';let s='';for await(const c of process.stdin)s+=c;const m=await import('data:text/javascript,'+encodeURIComponent(s));{checks}"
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
}
#[test]
fn true_guard_across_reordered_edges_copies_and_widening_reuses_existing_token() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = unit("good", profile);
        let module = backend_js::lower_unit(&unit).unwrap();
        assert_eq!(module.source().matches(".length").count(), 3); // two public views + one actual source length
        for index in [0, 1, 2, u64::from(u32::MAX)] {
            let expected = if index < 2 {
                [35, 32][index as usize]
            } else {
                0
            };
            assert_eq!(
                unit.execute(
                    FunctionId(0),
                    &[
                        Value::bytes(vec![35, 32]),
                        Value::bytes(vec![]),
                        Value::UInt {
                            ty: UInt::U32,
                            value: index
                        },
                        Value::UInt {
                            ty: UInt::U32,
                            value: 0
                        },
                        Value::Bool(true)
                    ],
                    100
                ),
                Ok(Value::UInt {
                    ty: UInt::U8,
                    value: expected
                })
            );
        }
        node(
            module.source(),
            r#"
   assert.equal(m.read(Uint8Array.of(35,32),new Uint8Array(),0,0,true),35);
   assert.equal(m.read(Uint8Array.of(35,32),new Uint8Array(),1,0,true),32);
   assert.equal(m.read(Uint8Array.of(35,32),new Uint8Array(),2,0,true),0);
   for(const sequence of [[2,2,0],[2,2,2,0]]){let reads=0;const view=Uint8Array.of(35,32);Object.defineProperty(view,'length',{get(){return sequence[Math.min(reads++,sequence.length-1)];}});assert.equal(m.read(view,new Uint8Array(),-0,0,true),35);assert.equal(reads,2);}
  "#,
        );
    }
}
#[test]
fn joins_duplicate_edges_changed_operands_effects_narrowing_and_wrong_branches_fall_back() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for mode in [
            "join",
            "duplicateEdges",
            "otherView",
            "otherIndex",
            "call",
            "length",
            "narrow",
            "lessEqual",
            "falseEdge",
            "wide",
            "replacedEdgeIndex",
        ] {
            let module = backend_js::lower_unit(&unit(mode, profile)).unwrap();
            assert!(module.source().matches(".length").count() >= 5, "{mode}");
            if mode != "wide" && mode != "otherView" && mode != "falseEdge" {
                node(
                    module.source(),
                    "assert.equal(m.read(Uint8Array.of(35,32),new Uint8Array(),0,0,true),35);",
                );
            }
        }
    }
}
#[test]
fn full_width_unproven_index_keeps_bounds_before_conversion() {
    let module = backend_js::lower_unit(&unit("wide", PointerWidth::Bits64)).unwrap();
    node(
        module.source(),
        r#"
  const original=Number,converted=[];function tracked(x){converted.push(x);return original(x);}tracked.isInteger=original.isInteger;globalThis.Number=tracked;
  try{assert.equal(m.read(Uint8Array.of(35),new Uint8Array(),18446744073709551615n,0,true),0);assert.deepEqual(converted,[]);}finally{globalThis.Number=original;}
 "#,
    );
}

#[test]
fn a_guard_after_get_on_a_dead_self_cycle_is_not_a_dominating_guard() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let function = Function {
            parameters: vec![Type::ByteSlice, u()],
            result: Type::UInt(UInt::U8),
            blocks: vec![
                Block {
                    parameters: vec![(v(0), Type::ByteSlice), (v(1), u())],
                    instructions: vec![ins(
                        2,
                        Operation::Literal(Value::UInt {
                            ty: UInt::U8,
                            value: 0,
                        }),
                    )],
                    terminator: Terminator::Return(v(2)),
                },
                Block {
                    parameters: vec![(v(10), Type::ByteSlice), (v(11), u())],
                    instructions: vec![
                        cast(12, 11),
                        ins(
                            13,
                            Operation::ByteSliceGet {
                                slice: v(10),
                                index: v(12),
                            },
                        ),
                        ins(14, Operation::ByteSliceLength(v(10))),
                        ins(
                            15,
                            Operation::Compare {
                                ty: z(),
                                op: Comparison::Less,
                                left: v(12),
                                right: v(14),
                            },
                        ),
                    ],
                    terminator: Terminator::Branch {
                        condition: v(15),
                        yes: edge(1, &[10, 11]),
                        no: edge(2, &[]),
                    },
                },
                Block {
                    parameters: vec![],
                    instructions: vec![ins(
                        20,
                        Operation::Literal(Value::UInt {
                            ty: UInt::U8,
                            value: 0,
                        }),
                    )],
                    terminator: Terminator::Return(v(20)),
                },
            ],
        };
        let unit = CompilationUnit::validate(
            vec![function],
            vec![Export {
                name: "read".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
        )
        .unwrap();
        let module = backend_js::lower_unit(&unit).unwrap();
        assert_eq!(module.source().matches(".length").count(), 4);
        node(
            module.source(),
            "assert.equal(m.read(new Uint8Array(),0),0);",
        );
    }
}
#[test]
fn private_abi_violation_still_checks_full_bigint_before_static_conversion() {
    // Deliberately violate the canonical U32 private ABI to exercise the retained
    // opaque AST token's defensive full-value bound. Not Core/Rust input evidence.
    let function = fixture("good")
        .remove(0)
        .validate(PointerWidth::Bits64)
        .unwrap();
    let private = backend_js::lower_scalar_private(&function).unwrap();
    let source = format!(
        "{}\nexport{{{} as read}};",
        private.module.source(),
        private.entry_name
    );
    node(
        &source,
        r#"
  const original=Number,converted=[];function tracked(x){converted.push(x);return original(x);}tracked.isInteger=original.isInteger;globalThis.Number=tracked;
  try{let reads=0;const view=Uint8Array.of(35);Object.defineProperty(view,'length',{get(){reads++;return 2n**65n;}});assert.throws(()=>m.read(view,new Uint8Array(),2n**64n-1n,0,true),e=>e.constructor===Error&&e.message==='Rust panic');assert.equal(reads,1);assert.deepEqual(converted,[]);}finally{globalThis.Number=original;}
 "#,
    );
}

// Actual Aeneas functional binds separate the widening, length observation and
// comparison into different blocks. Synthetic Core shape, not extracted source.
fn separated_binds(mode: &str) -> Vec<Function> {
    let mut functions = fixture("good");
    let main = &mut functions[0];
    main.blocks = vec![
        Block {
            parameters: vec![
                (v(0), Type::ByteSlice),
                (v(1), Type::ByteSlice),
                (v(2), u()),
                (v(3), u()),
                (v(4), Type::Bool),
            ],
            instructions: vec![cast(5, if mode == "changed-index" { 3 } else { 2 })],
            terminator: Terminator::Jump(edge(1, &[2, 0, 5, 1, 3, 4])),
        },
        Block {
            parameters: vec![
                (v(10), u()),
                (v(11), Type::ByteSlice),
                (v(12), z()),
                (v(13), Type::ByteSlice),
                (v(14), u()),
                (v(15), Type::Bool),
            ],
            instructions: vec![ins(16, Operation::ByteSliceLength(v(11)))],
            terminator: Terminator::Jump(edge(2, &[11, 10, 12, 16, 13, 14, 15])),
        },
        Block {
            parameters: vec![
                (v(20), Type::ByteSlice),
                (v(21), u()),
                (v(22), z()),
                (v(23), z()),
                (v(24), Type::ByteSlice),
                (v(25), u()),
                (v(26), Type::Bool),
            ],
            instructions: vec![ins(
                27,
                Operation::Compare {
                    ty: z(),
                    op: Comparison::Less,
                    left: v(22),
                    right: v(23),
                },
            )],
            terminator: Terminator::Branch {
                condition: v(27),
                yes: edge(3, &[20, 21, 24, 25, 26]),
                no: edge(4, &[]),
            },
        },
        Block {
            parameters: vec![
                (v(30), Type::ByteSlice),
                (v(31), u()),
                (v(32), Type::ByteSlice),
                (v(33), u()),
                (v(34), Type::Bool),
            ],
            instructions: vec![
                ins(35, Operation::Copy(v(31))),
                cast(36, 35),
                ins(
                    37,
                    Operation::ByteSliceGet {
                        slice: v(if mode == "changed-view" { 32 } else { 30 }),
                        index: v(36),
                    },
                ),
            ],
            terminator: Terminator::Return(v(37)),
        },
        Block {
            parameters: vec![],
            instructions: vec![ins(
                40,
                Operation::Literal(Value::UInt {
                    ty: UInt::U8,
                    value: 0,
                }),
            )],
            terminator: Terminator::Return(v(40)),
        },
    ];
    if mode == "effect" {
        main.blocks[1].instructions.push(ins(
            17,
            Operation::Call {
                function: FunctionId(1),
                arguments: vec![],
            },
        ));
    }
    if mode == "other-length" {
        main.blocks[1]
            .instructions
            .push(ins(17, Operation::ByteSliceLength(v(13))));
    }
    if mode == "join" {
        main.blocks.push(Block {
            parameters: vec![
                (v(50), Type::ByteSlice),
                (v(51), u()),
                (v(52), z()),
                (v(53), z()),
                (v(54), Type::ByteSlice),
                (v(55), u()),
                (v(56), Type::Bool),
            ],
            instructions: vec![],
            terminator: Terminator::Jump(edge(2, &[50, 51, 52, 53, 54, 55, 56])),
        });
    }
    functions
}
fn separated_unit(mode: &str, profile: PointerWidth) -> CompilationUnit {
    CompilationUnit::validate(
        separated_binds(mode),
        vec![Export {
            name: "read".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        profile,
    )
    .unwrap()
}
#[test]
fn separately_bound_length_and_widened_index_reuse_only_the_same_unique_pure_chain() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = separated_unit("good", profile);
        let module = backend_js::lower_unit(&unit).unwrap();
        assert_eq!(module.source().matches(".length").count(), 3);
        for index in [0, 1, 2, u64::from(u32::MAX)] {
            let expected = if index < 2 {
                [35, 32][index as usize]
            } else {
                0
            };
            assert_eq!(
                unit.execute(
                    FunctionId(0),
                    &[
                        Value::bytes(vec![35, 32]),
                        Value::bytes(vec![]),
                        Value::UInt {
                            ty: UInt::U32,
                            value: index
                        },
                        Value::UInt {
                            ty: UInt::U32,
                            value: 0
                        },
                        Value::Bool(true)
                    ],
                    100
                ),
                Ok(Value::UInt {
                    ty: UInt::U8,
                    value: expected
                })
            );
        }
        node(
            module.source(),
            r#"
          for(const index of [0,1,2,0xffffffff])assert.equal(m.read(Uint8Array.of(35,32),new Uint8Array(),index,0,true),index<2?[35,32][index]:0);
          for(const sequence of [[2,2,0],[2,2,2,0]]){let reads=0;const view=Uint8Array.of(35,32);Object.defineProperty(view,'length',{get(){return sequence[Math.min(reads++,sequence.length-1)];}});assert.equal(m.read(view,new Uint8Array(),-0,0,true),35);assert.equal(reads,2);}
        "#,
        );
    }
}
#[test]
fn separated_bound_provenance_revokes_for_different_views_indices_effects_lengths_and_joins() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for mode in [
            "changed-view",
            "changed-index",
            "effect",
            "other-length",
            "join",
        ] {
            let unit = separated_unit(mode, profile);
            let module = backend_js::lower_unit(&unit).unwrap();
            assert!(module.source().matches(".length").count() >= 5, "{mode}");
            if mode != "changed-view" {
                node(
                    module.source(),
                    "assert.equal(m.read(Uint8Array.of(35,32),new Uint8Array(),0,0,true),35);",
                );
            }
        }
    }
}

#[test]
fn indexed_profile_observes_the_second_bound_after_the_same_guard() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = unit("good", profile);
        let indexed =
            backend_js::lower_unit_with_byte_reads(&unit, backend_js::ByteReads::CheckEveryRead)
                .unwrap();
        let guarded = backend_js::lower_unit(&unit).unwrap();
        assert_ne!(indexed.source(), guarded.source());
        let compact =
            backend_js::lower_unit_with_byte_reads(&unit, backend_js::ByteReads::CompactLoop)
                .unwrap();
        assert_eq!(indexed.source(), compact.source());
        node(
            indexed.source(),
            r#"
          for (const stop of ['stable','shrink','throw','mutate']) {
            let reads = 0;
            const marker = {};
            const view = Uint8Array.of(35,32);
            Object.defineProperty(view,'length',{get(){
              if (++reads === 3) {
                if (stop==='throw') throw marker;
                if (stop==='shrink') return 0;
                if (stop==='mutate') view[0]=10;
              }
              return 2;
            }});
            const read = () => m.read(view,new Uint8Array(),-0,0,true);
            if(stop==='throw') assert.throws(read,e=>e===marker);
            else if(stop==='shrink') assert.throws(read,{name:'Error',message:'Rust panic'});
            else assert.equal(read(),stop==='mutate'?10:35);
            assert.equal(reads,3);
          }
          let reads=0;
          const view=Uint8Array.of(35,32);
          Object.defineProperty(view,'length',{get(){++reads;return 2}});
          assert.equal(m.read(view,new Uint8Array(),0xffffffff,0,true),0);
          assert.equal(reads,2);
        "#,
        );
    }
}
