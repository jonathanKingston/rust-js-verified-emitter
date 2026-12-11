//! Effects of the checked leaf plus its ordinarily lowered source constructor.
use super::*;
mod observer;
use std::{
    io::Write,
    process::{Command, Stdio},
};

const CONSTRUCTOR: &str = "readonly leaf requires the exact local zero-sentinel result constructor";

#[test]
#[ignore = "requires the exact retained unchanged TodoMVC LLBC and approved host table"]
fn actual_readonly_optional_element_leaves() {
    let input = read(std::env::var_os("LLBC_READONLY_LEAF_ACTUAL").unwrap());
    let bindings = fs::read(std::env::var_os("LLBC_READONLY_LEAF_BINDINGS").unwrap()).unwrap();
    let source: l::Source = serde_json::from_value(input.clone()).unwrap();
    let child = named(&source, "first_element_child").def_id;
    let render = named(&source, "render");
    assert!(
        render.body["Structured"]["body"]["statements"]
            .as_array()
            .unwrap()
            .iter()
            .any(
                |statement| statement["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]
                    == child
            )
    );
    let helper = named(&source, "optional_element").def_id;
    let child_leaf = witness(&input, &bindings, "first_element_child").unwrap();
    let record = child_leaf.receiver;
    for (name, host) in [
        ("first_element_child", "dom_first_child"),
        ("next_element_sibling", "dom_next_sibling"),
    ] {
        assert_eq!(
            witness(&input, &bindings, name).unwrap(),
            Leaf {
                receiver: record,
                host: named(&source, host).def_id,
                arguments: vec![Input::ReceiverField(0)],
                static_text_argument: None,
                result: Output::OptionalRecord { record, helper }
            }
        );
    }
    let closest = witness(&input, &bindings, "closest").unwrap();
    assert_eq!(closest.receiver, 7);
    assert_eq!(closest.host, named(&source, "dom_closest").def_id);
    assert_eq!(
        closest.arguments,
        [Input::ReceiverField(0), Input::Argument(1)]
    );
    assert_eq!(closest.static_text_argument, None);
    assert_eq!(closest.result, Output::OptionalRecord { record, helper });
}

fn statements(declaration: &mut Value) -> &mut Vec<Value> {
    declaration["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}

pub(super) fn verify_fixture(input: &Value, target: &str) {
    let source: l::Source = serde_json::from_value(input.clone()).unwrap();
    let helper = named(&source, "wrap_subscription");
    let leaf = witness(input, TEST_BINDINGS, "lookup").unwrap();
    let next = witness(input, TEST_BINDINGS, "following").unwrap();
    assert_eq!(leaf.host, named(&source, "find_topic").def_id);
    assert_eq!(next.host, named(&source, "next_topic").def_id);
    assert_ne!(leaf.host, next.host);
    assert_eq!(leaf.arguments, [Input::ReceiverField(1)]);
    assert_eq!(next.arguments, leaf.arguments);
    assert_eq!(leaf.static_text_argument, None);
    assert_eq!(next.static_text_argument, None);
    assert_eq!(leaf.result, next.result);
    let Output::OptionalRecord {
        record,
        helper: helper_id,
    } = leaf.result
    else {
        panic!("expected nominal owned Option");
    };
    assert_ne!(record, leaf.receiver);
    assert_eq!(helper_id, helper.def_id);

    refuses(input, "lookup", CONSTRUCTOR, |wrapper| {
        let argument = &mut statements(wrapper)[6]["kind"]["Call"]["call"]["args"][0];
        let place = argument["Move"].clone();
        assert!(place.is_object());
        *argument = json!({"Copy":[place, null]});
    });
    refuses(input, "lookup", CONSTRUCTOR, |wrapper| {
        let call = &mut statements(wrapper)[6]["kind"]["Call"];
        call["on_unwind"]["statements"][0]["kind"] = json!("Return");
    });
    refuses(
        input,
        "lookup",
        "readonly leaf requires an approved host declaration",
        |wrapper| {
            statements(wrapper)[4]["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"] =
                json!(helper_id);
        },
    );
    for mutation in [
        "/4/kind/Assign/1/BinaryOp/2/Const/Untagged/kind/Integer/Unsigned/1",
        "/5/kind/Switch/branches/1/statements/6/kind/Assign/1/Aggregate/0/Adt/1",
        "/5/kind/Switch/branches/1/statements/8/kind/StorageDead",
    ] {
        let mut changed = input.clone();
        let raw = method(&mut changed, "wrap_subscription");
        *raw.pointer_mut(&format!("/body/Structured/body/statements{mutation}"))
            .unwrap() = json!(7000);
        assert_eq!(
            witness(&changed, TEST_BINDINGS, "lookup").unwrap_err(),
            CONSTRUCTOR
        );
    }
    let profile = if target == "wasm32" {
        c::PointerWidth::Bits32
    } else {
        c::PointerWidth::Bits64
    };
    let unit = graph(&source, &leaf, profile, record, helper);
    verify_core(&unit);
    verify_oxc(&unit);
}

const WORD: c::Type = c::Type::UInt(c::UInt::U32);
const EMPTY: u32 = 91;
// Input, host value, public caller value. The failing case has no host value.
const CASES: [(u32, Option<u32>, u32); 5] = [
    (11, Some(0), EMPTY),
    (0, Some(17), 17),
    (17, Some(u32::MAX), u32::MAX),
    (u32::MAX, Some(1), 1),
    (9, None, 0),
];
fn word(value: u32) -> c::Value {
    c::Value::UInt {
        ty: c::UInt::U32,
        value: value.into(),
    }
}

fn graph(
    source: &l::Source,
    leaf: &Leaf,
    profile: c::PointerWidth,
    result_id: l::Id,
    helper: &l::Declaration,
) -> c::CompilationUnit {
    let receiver = c::RecordId(0);
    let record = c::RecordId(1);
    let optional = c::Type::OptionalRecord(record);
    let access = c::RecordAccess::ReadOnly;
    let layout = |names: &[&str]| c::RecordLayout {
        fields: names
            .iter()
            .map(|name| c::RecordField {
                name: (*name).into(),
                ty: WORD,
            })
            .collect(),
    };
    let records = RecordContext {
        shared_profile: Some(profile),
        ids: BTreeMap::from([(leaf.receiver, receiver), (result_id, record)]),
        layouts: vec![layout(&["tag", "raw"]), layout(&["raw"])],
        option_declaration: source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|decl| Some(decl.def_id) == l::option_schema::identify(source).unwrap()),
        host_signatures: BTreeMap::from([(
            leaf.host,
            host_calls::HostSignature {
                capability: c::HostCapabilityId(0),
                parameters: vec![WORD],
                result: WORD,
            },
        )]),
        ..RecordContext::default()
    };
    let constructor = crate::scalar_core::lower_raw(helper, &BTreeMap::new(), &records).unwrap();
    let signature = CallSignature {
        function: c::FunctionId(1),
        parameters: vec![c::Type::RecordRef {
            record: receiver,
            access,
        }],
        result: optional,
    };
    let checked = lower(
        leaf,
        &signature,
        &records,
        &BTreeMap::from([(
            helper.def_id,
            CallSignature {
                function: c::FunctionId(2),
                parameters: vec![WORD],
                result: optional,
            },
        )]),
    )
    .unwrap();
    // The renderer's storage planner is outside this test. A closed Core caller
    // supplies a readonly handle and inspects the private owned Option.
    let instruction = |id, operation| c::Instruction {
        result: c::ValueId(id),
        operation,
    };
    let returning = |parameter, id, operation| c::Block {
        parameters: parameter,
        instructions: vec![instruction(id, operation)],
        terminator: c::Terminator::Return(c::ValueId(id)),
    };
    let edge = |target| c::Edge {
        target: c::BlockId(target),
        arguments: vec![],
    };
    let entry = c::Function {
        parameters: vec![WORD],
        result: WORD,
        blocks: vec![
            c::Block {
                parameters: vec![(c::ValueId(0), WORD)],
                instructions: vec![
                    instruction(1, c::Operation::Literal(word(43))),
                    instruction(
                        2,
                        c::Operation::Record {
                            record: receiver,
                            fields: vec![c::ValueId(1), c::ValueId(0)],
                        },
                    ),
                    instruction(
                        3,
                        c::Operation::RecordAllocate {
                            value: c::ValueId(2),
                            access,
                        },
                    ),
                    instruction(
                        4,
                        c::Operation::Call {
                            function: c::FunctionId(1),
                            arguments: vec![c::ValueId(3)],
                        },
                    ),
                ],
                terminator: c::Terminator::MatchOptionalRecord {
                    option: c::ValueId(4),
                    some: edge(1),
                    none: edge(2),
                },
            },
            returning(
                vec![(c::ValueId(5), c::Type::Record(record))],
                6,
                c::Operation::RecordField {
                    record: c::ValueId(5),
                    field: 0,
                },
            ),
            returning(vec![], 7, c::Operation::Literal(word(EMPTY))),
        ],
    };
    c::CompilationUnit::validate_with_hosts(
        vec![entry, checked, constructor],
        vec![c::Export {
            name: "lookup".into(),
            function: c::FunctionId(0),
        }],
        c::Boundary::CheckedRustScalars,
        profile,
        records.layouts,
        vec![],
        vec![c::HostCapability {
            name: "find_topic".into(),
            parameters: vec![WORD],
            result: WORD,
        }],
    )
    .unwrap()
}

struct Host {
    trace: Vec<c::Value>,
    output: Option<u32>,
}
impl c::Host for Host {
    fn call(
        &mut self,
        capability: &c::HostCapability,
        arguments: &[c::Value],
    ) -> std::result::Result<c::Value, c::HostFailure> {
        assert_eq!(capability.name, "find_topic");
        let [value] = arguments else {
            panic!("one host operand");
        };
        self.trace.push(value.clone());
        self.output.map(word).ok_or_else(|| c::HostFailure {
            message: "original failure".into(),
        })
    }
}

fn verify_core(unit: &c::CompilationUnit) {
    for (raw, output, wanted) in CASES {
        let mut host = Host {
            trace: vec![],
            output,
        };
        let outcome = unit.execute_with_host(
            c::FunctionId(0),
            &[word(raw)],
            100,
            &mut unit.record_storage(),
            &mut host,
        );
        assert_eq!(host.trace, [word(raw)]);
        if output.is_none() {
            assert_eq!(
                outcome,
                Err(c::ExecutionError::HostFailure {
                    capability: c::HostCapabilityId(0),
                    error: c::HostFailure {
                        message: "original failure".into()
                    },
                })
            );
        } else {
            assert_eq!(outcome, Ok(word(wanted)));
        }
    }
}

fn verify_oxc(unit: &c::CompilationUnit) {
    let imports = [backend_js::HostImport {
        capability: c::HostCapabilityId(0),
        specifier: "data:text/javascript,export const find_topic=(x)=>globalThis.findTopic(x)",
        exported_name: "find_topic",
    }];
    let emit = || {
        backend_js::lower_unit_with_host_imports(unit, &imports)
            .unwrap()
            .source()
            .to_owned()
    };
    let js = emit();
    assert_eq!(js, emit());
    let mut node = Command::new("node")
        .args([
            "--input-type=module",
            "-e",
            r#"
            import assert from 'node:assert/strict';
            let source = '';
            for await (const bytes of process.stdin) source += bytes;
            const {lookup}=await import('data:text/javascript,'+encodeURIComponent(source));
            const original = Object.freeze({});
            for (const [raw, returned, wanted] of JSON.parse(process.argv[1])) {
              const trace = [];
              globalThis.findTopic = value => {
                trace.push(value);
                if (returned === null) throw original;
                return returned;
              };
              if (returned === null) assert.throws(() => lookup(raw), error => error === original);
              else assert.equal(lookup(raw), wanted);
              assert.deepEqual(trace, [raw]);
            }
        "#,
        ])
        .arg(serde_json::to_string(&CASES).unwrap())
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    node.stdin.take().unwrap().write_all(js.as_bytes()).unwrap();
    let output = node.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
