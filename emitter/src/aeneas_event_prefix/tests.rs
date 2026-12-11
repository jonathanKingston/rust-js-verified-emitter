use super::*;
use crate::{
    aeneas_drain::layout::Owned,
    compilation::{HostTargets, Program},
};
use backend_js::{CheckedExternalTargets, HostImport};
use std::{
    env, fs,
    io::Write,
    path::PathBuf,
    process::{Command, Stdio},
};

const WORD: c::Type = c::Type::UInt(c::UInt::U32);
const PROBE: c::HostCapabilityId = c::HostCapabilityId(0);

fn arm(app: c::Type, event: c::Type, tag: u32) -> c::Function {
    let v = c::ValueId;
    c::Function {
        parameters: vec![app, event],
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: vec![(v(0), app), (v(1), event)],
            instructions: vec![
                c::Instruction {
                    result: v(2),
                    operation: c::Operation::Literal(c::Value::UInt {
                        ty: c::UInt::U32,
                        value: tag.into(),
                    }),
                },
                c::Instruction {
                    result: v(3),
                    operation: c::Operation::RecordField {
                        record: v(1),
                        field: 0,
                    },
                },
                c::Instruction {
                    result: v(4),
                    operation: c::Operation::HostCall {
                        capability: PROBE,
                        arguments: vec![v(2), v(3)],
                    },
                },
            ],
            terminator: c::Terminator::Return(v(4)),
        }],
    }
}

#[test]
#[ignore = "requires the trusted functional event dispatch witness and retained unchanged TodoMVC sources"]
fn unchanged_aeneas_dispatch_selects_only_the_exact_arm() {
    let read = |var| fs::read(env::var_os(var).unwrap()).unwrap();
    let trusted = read("AENEAS_EVENT_WITNESS");
    let llbc = read("LLBC_DISPATCH_PREFIX_ACTUAL");
    let linked = PathBuf::from(env::var_os("AENEAS_EVENT_LINKED_DIR").unwrap());
    let lean = fs::read(linked.join("TodoDomLinked.lean")).unwrap();
    let lean_object = fs::read(linked.join("TodoDomLinked.olean")).unwrap();
    let prepare = |witness| {
        prepare_dispatch(
            DispatchArtifacts {
                witness,
                lean: &lean,
                lean_object: &lean_object,
                llbc: &llbc,
            },
            FunctionalReplay { witness: &trusted },
        )
    };
    let checked = prepare(&trusted).unwrap();
    assert_eq!(checked.declaration(), "TodoMvcModel.on_event");
    assert!(prepare(b"{}").is_err());
    let mut forged: serde_json::Value = serde_json::from_slice(&trusted).unwrap();
    forged["arms"][4]["role"]["literal"] = false.into();
    let forged = serde_json::to_vec(&forged).unwrap();
    assert!(
        prepare_dispatch(
            DispatchArtifacts {
                witness: &forged,
                lean: &lean,
                lean_object: &lean_object,
                llbc: &llbc
            },
            FunctionalReplay { witness: &forged }
        )
        .is_err()
    );

    let owned = Owned::new(&checked.0.app).unwrap();
    let mut names = owned.tables().record_ids.clone();
    let enum_ids = owned.tables().enum_ids.clone();
    let mut records = owned.records;
    let enums = owned.enums;
    let app = c::Type::External(c::ExternalType::Record {
        record: names["TodoMvcModel.App"],
        access: c::RecordAccess::ReadWrite,
    });
    let event = c::RecordId(records.len());
    names.insert("TodoMvcModel.js_dom.Event".into(), event);
    records.push(c::RecordLayout {
        fields: vec![c::RecordField {
            name: "raw".into(),
            ty: WORD,
        }],
    });
    let tables = LayoutTables {
        record_ids: &names,
        enum_ids: &enum_ids,
        records: &records,
        enums: &enums,
    };
    let mut functions = Vec::new();
    let linked: Vec<_> = checked
        .arms()
        .iter()
        .map(|source| {
            let function = c::FunctionId(functions.len());
            functions.push(arm(app, c::Type::Record(event), source.tag));
            BoundArm { source, function }
        })
        .collect();
    let root = c::FunctionId(functions.len());
    assert!(
        checked
            .lower(&tables, &functions, root, &linked[1..])
            .is_err()
    );
    let mut swapped: Vec<_> = linked
        .iter()
        .map(|arm| BoundArm {
            source: arm.source,
            function: arm.function,
        })
        .collect();
    let wrong = Arm {
        tag: linked[0].source.tag,
        constructor: linked[1].source.constructor.clone(),
        role: Role::Direct {
            callee: "TodoMvcModel.click".into(),
            literal: None,
        },
    };
    swapped[0].source = &wrong;
    assert!(checked.lower(&tables, &functions, root, &swapped).is_err());
    let mut registry = Registry {
        program: Program {
            functions,
            records,
            enums,
        },
        profile: c::PointerWidth::Bits64,
        declarations: BTreeMap::new(),
        record_ids: &names,
        enum_ids: &enum_ids,
        capabilities: vec![c::HostCapability {
            name: "probe".into(),
            parameters: vec![WORD, WORD],
            result: c::Type::Unit,
        }],
        targets: HostTargets::default(),
    };
    assert!(checked.append_to(&mut registry, &swapped).is_err());
    assert_eq!(registry.program.functions.len(), root.0);
    assert!(registry.declarations.is_empty());
    assert!(registry.targets.external.is_none());
    assert_eq!(checked.append_to(&mut registry, &linked).unwrap(), root);
    assert!(checked.append_to(&mut registry, &linked).is_err());
    assert_eq!(registry.declarations[checked.declaration()], root);
    let abi = registry.targets.external.unwrap();
    assert_eq!(abi.roots, [root]);
    let Program {
        functions,
        records,
        enums,
    } = registry.program;
    let unit = c::CompilationUnit::validate_with_external_hosts(
        functions,
        vec![c::Export {
            name: "run".into(),
            function: root,
        }],
        registry.profile,
        records,
        enums,
        registry.capabilities,
        abi,
    )
    .unwrap();
    let generated = backend_js::lower_unit_with_external_targets(&unit, &[HostImport {
        capability: PROBE,
        specifier: "data:text/javascript,export function probe(tag, raw) { globalThis.probe(tag, raw); }",
        exported_name: "probe",
    }], &[], None, CheckedExternalTargets { roots: &[root], effects: &[] }).unwrap();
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
