use super::*;
use crate::aeneas_drain::layout::Owned;
use backend_js::CheckedExternalTargets;
use std::{
    env, fs,
    io::Write,
    path::PathBuf,
    process::{Command, Stdio},
};

#[test]
#[ignore = "requires the actual trusted linked TodoMVC witness and source artifacts"]
fn checked_aeneas_helper_uses_original_live_store_order() {
    let read = |var| fs::read(env::var_os(var).unwrap()).unwrap();
    let trusted = read("AENEAS_SET_ALL_WITNESS");
    let linked = PathBuf::from(env::var_os("AENEAS_SET_ALL_LINKED_DIR").unwrap());
    let lean = fs::read(linked.join("TodoDomLinked.lean")).unwrap();
    let object = fs::read(linked.join("TodoDomLinked.olean")).unwrap();
    let llbc = read("AENEAS_SET_ALL_LLBC");
    let sources = SourceFiles {
        lean: &lean,
        lean_object: &object,
        llbc: &llbc,
    };
    let prepare = |witness, source| {
        prepare_set_all(
            SetAllArtifacts { witness, source },
            FunctionalReplay { witness: &trusted },
        )
    };
    let checked = prepare(&trusted, sources).unwrap();
    assert_eq!(checked.declaration(), "TodoMvcModel.todo.set_all");
    let original: serde_json::Value = serde_json::from_slice(&trusted).unwrap();
    for (key, value) in [
        ("format", serde_json::json!("aeneas-live-set-all-v0")),
        (
            "body",
            serde_json::json!("TodoMvcModel.todo.clear_completed_loop.body"),
        ),
        ("vectorField", serde_json::json!(1)),
        ("boolField", serde_json::json!(0)),
    ] {
        let mut forged = original.clone();
        forged[key] = value;
        let forged = serde_json::to_vec(&forged).unwrap();
        assert!(
            matches!(
                prepare_set_all(
                    SetAllArtifacts { witness: &forged, source: sources },
                    FunctionalReplay { witness: &trusted },
                ),
                Err(error) if error == "Aeneas set-all requires exact trusted functional replay"
            ),
            "{key}"
        );
    }
    for stale in [
        SourceFiles {
            lean: b"stale",
            ..sources
        },
        SourceFiles {
            lean_object: b"stale",
            ..sources
        },
        SourceFiles {
            llbc: b"stale",
            ..sources
        },
    ] {
        assert!(matches!(
            prepare(&trusted, stale),
            Err(error) if error == "Aeneas set-all source bytes differ from the trusted witness"
        ));
    }

    let layouts = Owned::new(&checked.0.layout).unwrap();
    let model = layouts.tables().record_ids["TodoMvcModel.todo.Model"];
    let mut capabilities = vec![];
    let root = c::FunctionId(0);
    let helper = c::FunctionId(1);
    let mut abi = c::ExternalAbi {
        roots: vec![root],
        capabilities: vec![],
    };
    let mut names = layouts.tables().record_ids.clone();
    names.insert("Other.Model".into(), model);
    let forged = LayoutTables {
        record_ids: &names,
        ..layouts.tables()
    };
    assert!(
        checked
            .lower(&forged, helper, &mut capabilities, &mut abi)
            .is_err()
    );
    assert!(
        checked
            .lower(&layouts.tables(), root, &mut capabilities, &mut abi)
            .is_err()
    );
    assert!(capabilities.is_empty() && abi.capabilities.is_empty());
    let live = checked
        .lower(&layouts.tables(), helper, &mut capabilities, &mut abi)
        .unwrap();
    assert_eq!(abi.roots, vec![root]);
    let input = c::Type::External(c::ExternalType::Record {
        record: model,
        access: c::RecordAccess::ReadWrite,
    });
    let driver = c::Function {
        parameters: vec![input],
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: vec![(c::ValueId(0), input)],
            instructions: vec![
                c::Instruction {
                    result: c::ValueId(1),
                    operation: c::Operation::Literal(c::Value::Bool(true)),
                },
                c::Instruction {
                    result: c::ValueId(2),
                    operation: c::Operation::Call {
                        function: helper,
                        arguments: vec![c::ValueId(0), c::ValueId(1)],
                    },
                },
                c::Instruction {
                    result: c::ValueId(3),
                    operation: c::Operation::Literal(c::Value::Unit),
                },
            ],
            terminator: c::Terminator::Return(c::ValueId(3)),
        }],
    };
    let effects: Vec<_> = abi
        .capabilities
        .iter()
        .map(|capability| capability.id)
        .collect();
    let unit = c::CompilationUnit::validate_with_external_hosts(
        vec![driver, live],
        vec![c::Export {
            name: "run".into(),
            function: root,
        }],
        c::PointerWidth::Bits64,
        layouts.records,
        layouts.enums,
        capabilities,
        abi,
    )
    .unwrap();
    assert!(
        backend_js::lower_unit_with_external_targets(
            &unit,
            &[],
            &[],
            None,
            CheckedExternalTargets {
                roots: &[root],
                effects: &[]
            }
        )
        .is_err()
    );
    let generated = backend_js::lower_unit_with_external_targets(
        &unit,
        &[],
        &[],
        None,
        CheckedExternalTargets {
            roots: &[root],
            effects: &effects,
        },
    )
    .unwrap();
    let mut node = Command::new("node")
        .args(["--input-type=module", "--eval", include_str!("tests.mjs")])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    node.stdin
        .take()
        .unwrap()
        .write_all(generated.source().as_bytes())
        .unwrap();
    let result = node.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
