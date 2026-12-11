//! Source and lowering checks for the ordered readonly handle leaves.
use super::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};

const WORD: c::Type = c::Type::UInt(c::UInt::U32);
const READ: c::RecordAccess = c::RecordAccess::ReadOnly;
const SLOT: c::RecordId = c::RecordId(0);
const HANDLE: c::Type = c::Type::RecordRef {
    record: SLOT,
    access: READ,
};
const DISTINCT_HANDLES: [u32; 3] = [0, 17, u32::MAX];
const ORDER: &str = "readonly leaf must forward one handle per formal in order";
const ARGUMENT: &str = "readonly leaf source argument or region mismatch";

fn handle_fields(count: usize) -> Vec<Input> {
    std::iter::once(Input::ReceiverField(0))
        .chain((1..count).map(|argument| Input::ArgumentField { argument, field: 0 }))
        .collect()
}

#[test]
#[ignore = "requires the retained TodoMVC LLBC and its approved host table"]
fn actual_readonly_handle_effects() {
    let input = read(std::env::var_os("LLBC_READONLY_LEAF_ACTUAL").unwrap());
    let bindings = fs::read(std::env::var_os("LLBC_READONLY_LEAF_BINDINGS").unwrap()).unwrap();
    let source: l::Source = serde_json::from_value(input.clone()).unwrap();
    for (name, declaration, host, count, result) in [
        ("append", 57, 33, 2, Output::Unit),
        ("insert_before", 58, 34, 3, Output::Unit),
        ("remove_node", 61, 37, 1, Output::Unit),
        ("id", 64, 40, 1, Output::ScalarU32),
    ] {
        assert_eq!(named(&source, name).def_id, declaration);
        assert_eq!(
            witness(&input, &bindings, name).unwrap(),
            Leaf {
                receiver: 6,
                host,
                arguments: handle_fields(count),
                static_text_argument: None,
                result,
            }
        );
    }
}

pub(super) fn verify_fixture(input: &Value, target: &str) {
    let source: l::Source = serde_json::from_value(input.clone()).unwrap();
    let receiver = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .find(|decl| {
            decl.item_meta.name.last().and_then(l::PathPart::ident) == Some("Subscription")
        })
        .unwrap()
        .def_id;
    let leaves = [
        ("pair_handles", "host_pair", 2, Output::Unit),
        ("insert_handle_before", "host_insert", 3, Output::Unit),
        ("read_handle_key", "read_key", 1, Output::ScalarU32),
    ]
    .map(|(method, host, count, result)| {
        let leaf = witness(input, TEST_BINDINGS, method).unwrap();
        assert_eq!(
            leaf,
            Leaf {
                receiver,
                host: named(&source, host).def_id,
                arguments: handle_fields(count),
                static_text_argument: None,
                result,
            }
        );
        (leaf, host)
    });
    assert_eq!(
        witness(input, TEST_BINDINGS, "reversed_handles").unwrap_err(),
        ORDER
    );
    assert_eq!(
        witness(input, TEST_BINDINGS, "mixed_nominal_handles").unwrap_err(),
        ARGUMENT
    );

    let original = "/body/Structured/body/statements";
    refuses(input, "insert_handle_before", ORDER, |decl| {
        let root = "/kind/Assign/1/Use/0/Copy/0/kind/Projection/0/kind/Projection/0";
        let receiver = decl
            .pointer(&format!("{original}/3{root}"))
            .unwrap()
            .clone();
        *decl.pointer_mut(&format!("{original}/5{root}")).unwrap() = receiver;
    });
    refuses(
        input,
        "insert_handle_before",
        "readonly leaf place identity/type mismatch",
        |decl| {
            decl.pointer_mut(&format!("{original}/8/kind/Call/call/args"))
                .unwrap()
                .as_array_mut()
                .unwrap()
                .swap(1, 2);
        },
    );
    refuses(input, "insert_handle_before", ARGUMENT, |decl| {
        decl["body"]["Structured"]["locals"]["locals"][2]["ty"]["Untagged"]["Ref"][0] =
            json!({"Body":1});
    });
    refuses(
        input,
        "insert_handle_before",
        "readonly leaf host unwind must retire only the original arguments in order",
        |decl| {
            decl.pointer_mut(&format!("{original}/8/kind/Call/on_unwind/statements"))
                .unwrap()
                .as_array_mut()
                .unwrap()
                .swap(0, 1);
        },
    );
    refuses(
        input,
        "insert_handle_before",
        "readonly leaf host argument scope escapes its call",
        |decl| {
            decl.pointer_mut(original)
                .unwrap()
                .as_array_mut()
                .unwrap()
                .swap(9, 10);
        },
    );
    refuses(
        input,
        "insert_handle_before",
        "readonly leaf requires an approved host declaration",
        |decl| {
            *decl
                .pointer_mut(&format!(
                    "{original}/8/kind/Call/call/func/Regular/kind/Fun"
                ))
                .unwrap() = json!(7000);
        },
    );
    refuses(
        input,
        "read_handle_key",
        "readonly leaf place identity/type mismatch",
        |decl| {
            *decl
                .pointer_mut(&format!("{original}/3/kind/Call/dest/kind/Local"))
                .unwrap() = json!(2);
        },
    );
    refuses(
        input,
        "read_handle_key",
        "readonly leaf host argument or result inventory mismatch",
        |decl| {
            let foreign = named(&source, "emit_notice").def_id;
            *decl
                .pointer_mut(&format!(
                    "{original}/3/kind/Call/call/func/Regular/kind/Fun"
                ))
                .unwrap() = json!(foreign);
        },
    );
    refuses(
        input,
        "read_handle_key",
        "readonly leaf result or argument scope escapes",
        |decl| {
            let body = decl.pointer_mut(original).unwrap().as_array_mut().unwrap();
            body.insert(5, json!({"id":7000,"kind":{"StorageDead":2}}));
        },
    );

    let profile = if target == "wasm32" {
        c::PointerWidth::Bits32
    } else {
        c::PointerWidth::Bits64
    };
    let unit = compilation_unit(profile, receiver, &leaves);
    verify_core(&unit);
    verify_oxc(&unit);
}

fn caller(aliased: bool) -> c::Function {
    let count = if aliased { 1 } else { 3 };
    let parameters = (0..count)
        .map(|position| (c::ValueId(position), WORD))
        .collect();
    let mut instructions = Vec::new();
    let mut push = |operation| {
        let result = c::ValueId(count + instructions.len());
        instructions.push(c::Instruction { result, operation });
        result
    };
    let mut references: Vec<_> = (0..count)
        .map(|position| {
            let value = push(c::Operation::Record {
                record: SLOT,
                fields: vec![c::ValueId(position)],
            });
            push(c::Operation::RecordAllocate {
                value,
                access: READ,
            })
        })
        .collect();
    references.resize(3, references[0]);
    let mut call = |relative: usize, arity: usize| {
        push(c::Operation::Call {
            function: c::FunctionId(2 + relative),
            arguments: references[..arity].to_vec(),
        })
    };
    call(0, 2);
    call(1, 3);
    let result = call(2, 1);
    c::Function {
        parameters: vec![WORD; count],
        result: WORD,
        blocks: vec![c::Block {
            parameters,
            instructions,
            terminator: c::Terminator::Return(result),
        }],
    }
}

fn compilation_unit(
    profile: c::PointerWidth,
    receiver: l::Id,
    leaves: &[(Leaf, &str); 3],
) -> c::CompilationUnit {
    let layouts = vec![c::RecordLayout {
        fields: vec![c::RecordField {
            name: "raw".into(),
            ty: WORD,
        }],
    }];
    let hosts: Vec<_> = leaves
        .iter()
        .map(|(leaf, name)| c::HostCapability {
            name: (*name).into(),
            parameters: vec![WORD; leaf.arguments.len()],
            result: if leaf.result == Output::ScalarU32 {
                WORD
            } else {
                c::Type::Unit
            },
        })
        .collect();
    let records = RecordContext {
        shared_profile: Some(profile),
        ids: BTreeMap::from([(receiver, SLOT)]),
        layouts: layouts.clone(),
        host_signatures: leaves
            .iter()
            .zip(&hosts)
            .enumerate()
            .map(|(index, ((leaf, _), host))| {
                (
                    leaf.host,
                    host_calls::HostSignature {
                        capability: c::HostCapabilityId(index),
                        parameters: host.parameters.clone(),
                        result: host.result,
                    },
                )
            })
            .collect(),
        ..RecordContext::default()
    };
    let mut functions = vec![caller(false), caller(true)];
    for (index, ((leaf, _), host)) in leaves.iter().zip(&hosts).enumerate() {
        let mut signature = CallSignature {
            function: c::FunctionId(2 + index),
            parameters: vec![HANDLE; host.parameters.len()],
            result: host.result,
        };
        let lowered = lower(leaf, &signature, &records, &BTreeMap::new()).unwrap();
        for (index, instruction) in lowered.blocks[0].instructions[..host.parameters.len()]
            .iter()
            .enumerate()
        {
            assert!(
                matches!(instruction.operation, c::Operation::RecordRead { record, field: 0 } if record == c::ValueId(index))
            );
        }
        if index == 1 {
            signature.parameters[2] = c::Type::RecordRef {
                record: c::RecordId(1),
                access: READ,
            };
            assert_eq!(
                lower(leaf, &signature, &records, &BTreeMap::new()).unwrap_err(),
                "readonly leaf argument requires the declared receiver layout"
            );
        }
        functions.push(lowered);
    }
    c::CompilationUnit::validate_with_hosts(
        functions,
        vec![
            c::Export {
                name: "exercise".into(),
                function: c::FunctionId(0),
            },
            c::Export {
                name: "aliased".into(),
                function: c::FunctionId(1),
            },
        ],
        c::Boundary::CheckedRustScalars,
        profile,
        layouts,
        vec![],
        hosts,
    )
    .unwrap()
}

fn word(value: u32) -> c::Value {
    c::Value::UInt {
        ty: c::UInt::U32,
        value: value.into(),
    }
}

struct Host {
    fail: Option<usize>,
    calls: Vec<(String, Vec<c::Value>)>,
}
impl c::Host for Host {
    fn call(
        &mut self,
        capability: &c::HostCapability,
        arguments: &[c::Value],
    ) -> std::result::Result<c::Value, c::HostFailure> {
        self.calls
            .push((capability.name.clone(), arguments.to_vec()));
        if self.fail == Some(self.calls.len() - 1) {
            Err(c::HostFailure {
                message: "original exception".into(),
            })
        } else if let ("read_key", [c::Value::UInt { value, .. }]) =
            (capability.name.as_str(), arguments)
        {
            Ok(word(u32::MAX - *value as u32))
        } else {
            Ok(c::Value::Unit)
        }
    }
}

fn verify_core(unit: &c::CompilationUnit) {
    for (index, arguments) in [DISTINCT_HANDLES.as_slice(), &[17]].into_iter().enumerate() {
        let (parent, child, marker) = if index == 0 {
            (
                DISTINCT_HANDLES[0],
                DISTINCT_HANDLES[1],
                DISTINCT_HANDLES[2],
            )
        } else {
            (17, 17, 17)
        };
        let ordered = [
            ("host_pair".into(), vec![word(parent), word(child)]),
            (
                "host_insert".into(),
                vec![word(parent), word(child), word(marker)],
            ),
            ("read_key".into(), vec![word(parent)]),
        ];
        for fail in [None, Some(0), Some(1), Some(2)] {
            let mut host = Host {
                fail,
                calls: vec![],
            };
            let result = unit.execute_with_host(
                c::FunctionId(index),
                &arguments.iter().copied().map(word).collect::<Vec<_>>(),
                100,
                &mut unit.record_storage(),
                &mut host,
            );
            assert_eq!(host.calls, ordered[..fail.map_or(3, |call| call + 1)]);
            let expected = if let Some(call) = fail {
                Err(c::ExecutionError::HostFailure {
                    capability: c::HostCapabilityId(call),
                    error: c::HostFailure {
                        message: "original exception".into(),
                    },
                })
            } else {
                Ok(word(u32::MAX - parent))
            };
            assert_eq!(result, expected);
        }
    }
}

fn verify_oxc(unit: &c::CompilationUnit) {
    let imports = [
        (
            "host_pair",
            "data:text/javascript,export const host_pair=(...xs)=>globalThis.forward(0,xs)",
        ),
        (
            "host_insert",
            "data:text/javascript,export const host_insert=(...xs)=>globalThis.forward(1,xs)",
        ),
        (
            "read_key",
            "data:text/javascript,export const read_key=(...xs)=>globalThis.forward(2,xs)",
        ),
    ]
    .into_iter()
    .enumerate()
    .map(
        |(index, (exported_name, specifier))| backend_js::HostImport {
            capability: c::HostCapabilityId(index),
            exported_name,
            specifier,
        },
    )
    .collect::<Vec<_>>();
    let js = backend_js::lower_unit_with_host_imports(unit, &imports).unwrap();
    let source = r#"
        import assert from 'node:assert/strict';
        let input='';
        for await (const bytes of process.stdin) input+=bytes;
        const {exercise, aliased}=await import('data:text/javascript,'+encodeURIComponent(input));
        const original=Object.freeze({});
        for (const [call,args,raws] of [[exercise,[0,17,0xffffffff],[0,17,0xffffffff]],[aliased,[17],[17,17,17]]]) {
            const [parent,child,marker]=raws;
            const expected=[[0,[parent,child]],[1,[parent,child,marker]],[2,[parent]]];
            for (const fail of [-1,0,1,2]) {
                const trace=[];
                globalThis.forward=(index,values)=>{
                    trace.push([index,values]);
                    if(index===fail) throw original;
                    return index===2 ? 0xffffffff-values[0] : undefined;
                };
                if(fail===-1) assert.equal(call(...args),0xffffffff-parent);
                else assert.throws(()=>call(...args),error=>error===original);
                assert.deepEqual(trace,expected.slice(0,fail<0?3:fail+1));
            }
        }
    "#;
    let mut child = Command::new("node")
        .args(["--input-type=module", "-e", source])
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(js.source().as_bytes())
        .unwrap();
    let outcome = child.wait_with_output().unwrap();
    assert!(
        outcome.status.success(),
        "{}",
        String::from_utf8_lossy(&outcome.stderr)
    );
}
