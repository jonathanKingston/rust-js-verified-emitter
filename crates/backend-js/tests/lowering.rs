use backend_js::{LoweringError, OVERFLOW_TRAP, lower_checked_u32_add};
use core_ir::*;
use std::{
    fs,
    io::Write,
    path::PathBuf,
    process::{Command, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
};
fn ty() -> Type {
    Type::UInt(UInt::U32)
}
fn id(n: usize) -> ValueId {
    ValueId(n)
}
fn int(value: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: value.into(),
    }
}
fn instruction(result: usize, operation: Operation) -> Instruction {
    Instruction {
        result: id(result),
        operation,
    }
}
fn add(left: usize, right: usize) -> Operation {
    Operation::Binary {
        ty: UInt::U32,
        op: Arithmetic::Add,
        overflow: Overflow::Checked,
        left: id(left),
        right: id(right),
    }
}
fn raw() -> Function {
    Function {
        parameters: vec![ty(), ty()],
        result: ty(),
        blocks: vec![Block {
            parameters: vec![(id(71), ty()), (id(4), ty())],
            instructions: vec![instruction(900, add(71, 4))],
            terminator: Terminator::Return(id(900)),
        }],
    }
}
fn validated(function: Function) -> ValidatedFunction {
    function.validate(PointerWidth::Bits64).unwrap()
}

struct ModuleFile(PathBuf);
impl ModuleFile {
    fn new(source: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "core-add-js-{}-{stamp}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&dir).unwrap();
        let path = dir.join("generated.mjs");
        fs::write(&path, source).unwrap();
        Self(path)
    }
    fn run(&self, script: &str, input: &str) -> String {
        let mut child = Command::new("node")
            .args(["--input-type=module", "--eval", script])
            .arg(&self.0)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(input.as_bytes())
            .unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap()
    }
}
impl Drop for ModuleFile {
    fn drop(&mut self) {
        fs::remove_dir_all(self.0.parent().unwrap()).unwrap();
    }
}
const LOAD: &str = "import {pathToFileURL} from 'node:url'; const m=await import(pathToFileURL(process.argv[1]).href);";

#[test]
fn generated_helper_matches_core_native_and_bigint_across_full_u32_domain_samples() {
    let function = validated(raw());
    let output = lower_checked_u32_add(&function, "run").unwrap();
    assert!(output.scopes().unresolved.is_empty());
    assert_eq!(
        output
            .scopes()
            .bindings
            .iter()
            .filter(|b| b.name.contains("checkedAddU32"))
            .count(),
        1
    );
    assert!(output.source().contains(OVERFLOW_TRAP));
    let file = ModuleFile::new(output.source());
    assert!(
        Command::new("node")
            .arg("--check")
            .arg(&file.0)
            .status()
            .unwrap()
            .success()
    );
    let edges = [0, 1, 2, 255, 65535, 1 << 31, u32::MAX - 1, u32::MAX];
    let mut cases = vec![];
    for a in edges {
        for b in edges {
            cases.push((a, b));
        }
    }
    // Exact overflow frontier, not just random mostly-overflowing pairs.
    let mut seed = 0x0123_4567_u32;
    for _ in 0..4096 {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        let a = seed;
        cases.push((a, u32::MAX - a));
        if a > 0 {
            cases.push((a, u32::MAX - a + 1));
        }
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        cases.push((a, seed));
    }
    let input: String = cases.iter().map(|(a, b)| format!("{a},{b}\n")).collect();
    let script = format!(
        "{LOAD} if(Object.keys(m).join(',')!=='run')throw Error('helper escaped'); let input='';for await(const chunk of process.stdin)input+=chunk;for(const line of input.trim().split('\\n')){{const [a,b]=line.split(',').map(Number);const exact=BigInt(a)+BigInt(b);let got;try{{got='ok:'+m.run(a,b)}}catch(e){{if(e!=='{OVERFLOW_TRAP}')throw e;got='overflow'}}const expected=exact>4294967295n?'overflow':'ok:'+exact;if(got!==expected)throw Error(line+':'+got);console.log(got)}}"
    );
    let results = file.run(&script, &input);
    let results: Vec<_> = results.lines().collect();
    assert_eq!(results.len(), cases.len());
    for ((a, b), result) in cases.into_iter().zip(results) {
        let native = a.checked_add(b);
        let core = function.execute(&[int(a), int(b)]);
        assert_eq!(
            core,
            native.map(int).ok_or(ExecutionError::Trap(Trap::Overflow))
        );
        assert_eq!(
            result,
            native.map_or_else(|| "overflow".into(), |n| format!("ok:{n}"))
        );
    }
}

#[test]
fn ordered_chained_additions_copies_and_literals_match_core() {
    let mut f = raw();
    f.blocks[0].instructions.extend([
        instruction(8, Operation::Literal(int(1))),
        instruction(20, Operation::Copy(id(900))),
        instruction(2, add(20, 8)),
    ]);
    f.blocks[0].terminator = Terminator::Return(id(2));
    let function = validated(f);
    let source = lower_checked_u32_add(&function, "run").unwrap();
    let helper = source
        .scopes()
        .bindings
        .iter()
        .find(|b| b.name.contains("checkedAddU32"))
        .unwrap();
    assert_eq!(helper.references.len(), 2);
    let file = ModuleFile::new(source.source());
    assert_eq!(file.run(&format!("{LOAD} console.log(m.run(20,21));for(const [a,b]of [[4294967295,1],[4294967294,1]]){{try{{m.run(a,b);throw Error('missing overflow')}}catch(e){{if(e!=='{OVERFLOW_TRAP}')throw e;console.log(e)}}}}"),""),format!("42\n{OVERFLOW_TRAP}\n{OVERFLOW_TRAP}\n"));
    assert_eq!(function.execute(&[int(20), int(21)]), Ok(int(42)));
    assert_eq!(
        function.execute(&[int(u32::MAX - 1), int(1)]),
        Err(ExecutionError::Trap(Trap::Overflow))
    );
}

#[test]
fn unused_addition_still_traps_and_helper_is_private() {
    let mut f = raw();
    f.blocks[0].terminator = Terminator::Return(id(71));
    let function = validated(f);
    let source = lower_checked_u32_add(&function, "run").unwrap();
    let file = ModuleFile::new(source.source());
    assert_eq!(file.run(&format!("{LOAD} console.log(m.run(20,22));try{{m.run(4294967295,1);throw Error('dead add removed')}}catch(e){{if(e!=='{OVERFLOW_TRAP}')throw e;console.log(e)}}"),""),format!("20\n{OVERFLOW_TRAP}\n"));
    assert_eq!(
        function.execute(&[int(u32::MAX), int(1)]),
        Err(ExecutionError::Trap(Trap::Overflow))
    );
}

#[test]
fn literal_only_and_parameter_return_need_no_helper_and_are_deterministic() {
    let mut f = raw();
    f.blocks[0].instructions.clear();
    f.blocks[0].terminator = Terminator::Return(id(71));
    let function = validated(f);
    let first = lower_checked_u32_add(&function, "run").unwrap();
    let second = lower_checked_u32_add(&function, "run").unwrap();
    assert_eq!(first.source(), second.source());
    assert!(!first.source().contains("checkedAddU32"));
    let file = ModuleFile::new(first.source());
    assert_eq!(
        file.run(
            &format!(
                "{LOAD} console.log(m.run(4294967295,0));console.log(Object.is(m.run(0,0),0));"
            ),
            ""
        ),
        "4294967295\ntrue\n"
    );
    let f = Function {
        parameters: vec![],
        result: ty(),
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![instruction(5, Operation::Literal(int(42)))],
            terminator: Terminator::Return(id(5)),
        }],
    };
    let source = lower_checked_u32_add(&validated(f), "run").unwrap();
    assert!(!source.source().contains("checkedAddU32"));
    let file = ModuleFile::new(source.source());
    assert_eq!(
        file.run(&format!("{LOAD}console.log(m.run());"), ""),
        "42\n"
    );
}

#[test]
fn unsupported_operations_are_refused_even_when_unused() {
    for operation in [
        Operation::Binary {
            ty: UInt::U32,
            op: Arithmetic::Add,
            overflow: Overflow::Wrapping,
            left: id(71),
            right: id(4),
        },
        Operation::Binary {
            ty: UInt::U32,
            op: Arithmetic::Sub,
            overflow: Overflow::Checked,
            left: id(71),
            right: id(4),
        },
        Operation::Binary {
            ty: UInt::U32,
            op: Arithmetic::Mul,
            overflow: Overflow::Checked,
            left: id(71),
            right: id(4),
        },
        Operation::Cast {
            value: id(71),
            target: UInt::U32,
        },
        Operation::Compare {
            ty: ty(),
            op: Comparison::Equal,
            left: id(71),
            right: id(4),
        },
        Operation::Literal(Value::UInt {
            ty: UInt::U8,
            value: 1,
        }),
    ] {
        let mut f = raw();
        f.blocks[0].instructions[0].operation = operation;
        f.blocks[0].terminator = Terminator::Return(id(71));
        assert_eq!(
            lower_checked_u32_add(&validated(f), "run").unwrap_err(),
            LoweringError::UnsupportedOperation(id(900))
        );
    }
}

#[test]
fn unsupported_control_and_signatures_are_refused() {
    let mut f = raw();
    f.blocks[0].terminator = Terminator::Trap(Trap::Explicit);
    assert_eq!(
        lower_checked_u32_add(&validated(f), "run").unwrap_err(),
        LoweringError::UnsupportedControlFlow
    );
    let mut f = raw();
    f.blocks.push(Block {
        parameters: vec![],
        instructions: vec![],
        terminator: Terminator::Trap(Trap::Explicit),
    });
    assert_eq!(
        lower_checked_u32_add(&validated(f), "run").unwrap_err(),
        LoweringError::UnsupportedControlFlow
    );
    for ty in [Type::Bool, Type::UInt(UInt::U8), Type::UInt(UInt::Usize)] {
        let f = Function {
            parameters: vec![ty],
            result: ty,
            blocks: vec![Block {
                parameters: vec![(id(0), ty)],
                instructions: vec![],
                terminator: Terminator::Return(id(0)),
            }],
        };
        assert_eq!(
            lower_checked_u32_add(&validated(f), "run").unwrap_err(),
            LoweringError::UnsupportedSignature
        );
    }
}

#[test]
fn export_injection_is_refused_without_any_raw_source_path() {
    let function = validated(raw());
    for name in ["run;globalThis.pwned=1", "return", "", "x\n"] {
        assert!(matches!(
            lower_checked_u32_add(&function, name),
            Err(LoweringError::Construction(_))
        ));
    }
}

#[test]
fn scalar_dag_preserves_branch_transfer_and_native_error_contract() {
    use backend_js::lower_scalar_private;
    let f = Function {
        parameters: vec![ty(), ty(), Type::Bool],
        result: ty(),
        blocks: vec![
            Block {
                parameters: vec![(id(0), ty()), (id(1), ty()), (id(2), Type::Bool)],
                instructions: vec![],
                terminator: Terminator::Branch {
                    condition: id(2),
                    yes: Edge {
                        target: BlockId(1),
                        arguments: vec![id(1), id(0)],
                    },
                    no: Edge {
                        target: BlockId(2),
                        arguments: vec![id(0), id(1)],
                    },
                },
            },
            Block {
                parameters: vec![(id(3), ty()), (id(4), ty())],
                instructions: vec![instruction(
                    5,
                    Operation::Binary {
                        ty: UInt::U32,
                        op: Arithmetic::Sub,
                        overflow: Overflow::Checked,
                        left: id(3),
                        right: id(4),
                    },
                )],
                terminator: Terminator::Return(id(5)),
            },
            Block {
                parameters: vec![(id(6), ty()), (id(7), ty())],
                instructions: vec![instruction(8, add(6, 7))],
                terminator: Terminator::Return(id(8)),
            },
        ],
    };
    let generated = lower_scalar_private(&validated(f)).unwrap();
    let source = format!(
        "{}\nexport {{ {} as run }};",
        generated.module.source(),
        generated.entry_name
    );
    let file = ModuleFile::new(&source);
    assert_eq!(file.run(&format!("{LOAD}console.log(m.run(2,9,true));console.log(m.run(2,9,false));for(const args of [[9,2,true],[4294967295,1,false]]){{try{{m.run(...args);throw 7}}catch(e){{console.log(e instanceof Error);console.log(e.message)}}}}"),""),"7\n11\ntrue\nRust panic\ntrue\nRust panic\n");
}

#[test]
fn complete_unit_guards_aliases_multiple_signatures_and_ownership() {
    let boolean = validated(Function {
        parameters: vec![Type::Bool, ty()],
        result: Type::Bool,
        blocks: vec![Block {
            parameters: vec![(id(0), Type::Bool), (id(1), ty())],
            instructions: vec![],
            terminator: Terminator::Return(id(0)),
        }],
    });
    let constant = validated(Function {
        parameters: vec![],
        result: ty(),
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![instruction(0, Operation::Literal(int(42)))],
            terminator: Terminator::Return(id(0)),
        }],
    });
    let unit = CompilationUnit::new(
        vec![validated(raw()), boolean, constant],
        vec![
            Export {
                name: "sum".into(),
                function: FunctionId(0),
            },
            Export {
                name: "alias".into(),
                function: FunctionId(0),
            },
            Export {
                name: "flag".into(),
                function: FunctionId(1),
            },
            Export {
                name: "answer".into(),
                function: FunctionId(2),
            },
        ],
        Boundary::CheckedRustScalars,
    )
    .unwrap();
    let generated = backend_js::lower_unit(&unit).unwrap();
    assert_eq!(
        generated.source(),
        backend_js::lower_unit(&unit).unwrap().source()
    );
    assert_eq!(
        generated.scopes().unresolved,
        vec!["Error", "Number", "RangeError", "TypeError"]
    );
    let file = ModuleFile::new(generated.source());
    assert_eq!(file.run(&format!(r#"{LOAD}
      import assert from 'node:assert/strict';
      assert.equal(m.sum(2,3),5);assert.equal(m.alias(2,3),5);
      assert.equal(m.answer(),42);assert.equal(m.answer('ignored'),42);assert.equal(m.sum(2,3,'ignored'),5);assert.throws(()=>m.sum(1),RangeError);assert.throws(()=>m.flag(),TypeError);assert.equal(m.flag(true,4294967295),true);
      for(const n of [-1,2**32,NaN,Infinity,1.5,1n,'1',null,undefined,{{}}])assert.throws(()=>m.sum(n,1),RangeError);
      for(const b of [0,1,'true',null,undefined,{{}}])assert.throws(()=>m.flag(b,1),TypeError);
      let hooks=0;const hostile={{[Symbol.toPrimitive](){{hooks++;return 1}}}};
      assert.throws(()=>m.sum(hostile,1),RangeError);assert.equal(hooks,0);
      assert.throws(()=>m.sum(4294967295,1),e=>e instanceof Error&&e.message==='Rust panic');
      assert.ok(Object.is(m.sum(-0,-0),-0));
      console.log('unit pass');
    "#),""),"unit pass\n");
}
#[test]
fn unit_exports_and_target_admission_refuse_invalid_inputs() {
    assert!(CompilationUnit::new(vec![], vec![], Boundary::CheckedRustScalars).is_err());
    assert!(
        CompilationUnit::new(
            vec![validated(raw())],
            vec![Export {
                name: "x".into(),
                function: FunctionId(9)
            }],
            Boundary::CheckedRustScalars
        )
        .is_err()
    );
    assert!(
        CompilationUnit::new(
            vec![validated(raw())],
            vec![
                Export {
                    name: "x".into(),
                    function: FunctionId(0)
                },
                Export {
                    name: "x".into(),
                    function: FunctionId(0)
                }
            ],
            Boundary::CheckedRustScalars
        )
        .is_err()
    );
    let unit = CompilationUnit::new(
        vec![validated(raw())],
        vec![Export {
            name: "x;bad()".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
    )
    .unwrap();
    assert!(backend_js::lower_unit(&unit).is_err());
}

#[test]
fn unit_result_keeps_public_checks_for_unused_arguments() {
    let f = validated(Function {
        parameters: vec![ty()],
        result: Type::Unit,
        blocks: vec![Block {
            parameters: vec![(id(0), ty())],
            instructions: vec![instruction(1, Operation::Literal(Value::Unit))],
            terminator: Terminator::Return(id(1)),
        }],
    });
    let mut boolean = f.ir().clone();
    boolean.parameters[0] = Type::Bool;
    boolean.blocks[0].parameters[0].1 = Type::Bool;
    let unit = CompilationUnit::new(
        vec![f, validated(boolean)],
        vec![
            Export {
                name: "ignore".into(),
                function: FunctionId(0),
            },
            Export {
                name: "flag".into(),
                function: FunctionId(1),
            },
        ],
        Boundary::CheckedRustScalars,
    )
    .unwrap();
    let module = backend_js::lower_unit(&unit).unwrap();
    let file = ModuleFile::new(module.source());
    let script = "import{pathToFileURL}from'node:url';import assert from'node:assert/strict';const m=await import(pathToFileURL(process.argv[1]));for(const n of [0,-0,1,4294967295])assert.equal(m.ignore(n),undefined);let touched=0;const hostile={valueOf(){touched++;return 1}};for(const v of [undefined,null,true,'1',1n,NaN,Infinity,-1,4294967296,hostile])assert.throws(()=>m.ignore(v),RangeError);assert.equal(touched,0);assert.equal(m.ignore(1,hostile),undefined);for(const b of [false,true])assert.equal(m.flag(b),undefined);for(const v of [0,'true',undefined,null,hostile])assert.throws(()=>m.flag(v),TypeError);assert.equal(touched,0);console.log('unit guards pass');";
    assert_eq!(file.run(script, ""), "unit guards pass\n");
}
