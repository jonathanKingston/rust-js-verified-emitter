//! Scoped mixed-frontend replay of the original browser DoubleClick arm.
use crate::{
    aeneas_core,
    compilation::HostTargets,
    llbc as l,
    llbc_unit::{LoweredLlbc, PrivateDependencies, lower_configured},
};
use backend_js::{
    CheckedExternalTargets, CheckedOwnedRecordImport, CheckedWireImport, CheckedWireTargets,
    HostImport, WireFieldTarget,
};
use core_ir as c;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
};

const EDIT: &str = "TodoMvcModel.begin_edit";
const MATCHES: &str = "TodoMvcModel.matches";
const TARGET: &str = "TodoMvcModel.target_id";
const APPLY: &str = "TodoMvcModel.apply";
const EVENT: &str = "TodoMvcModel.js_dom.Event";
const ELEMENT: &str = "TodoMvcModel.js_dom.Element";

fn exact_edit_schedule(
    body: &Value,
    app: usize,
    model: usize,
    listeners: usize,
    selector: &str,
) -> bool {
    let event = json!(["param", 1]);
    let original = json!(["param", 0]);
    let updated = json!([
        "record",
        app,
        [
            ["field", app, model, original],
            ["local", 1],
            ["field", app, listeners, original]
        ]
    ]);
    *body
        == json!([
            "bind",
            "bool",
            [
                "call",
                MATCHES,
                [event, ["str_literal", selector.as_bytes()]]
            ],
            [
                "branch",
                ["local", 0],
                [
                    "bind",
                    "optional_u32",
                    ["call", TARGET, [event]],
                    [
                        "bind",
                        "unit",
                        ["call", APPLY, [updated, ["boolean", false]]],
                        ["ret", updated]
                    ]
                ],
                ["ret", original]
            ]
        ])
}

fn relocate_matches(
    functions: &mut [c::Function],
    records: &[c::RecordId],
    start: usize,
    host: c::HostCapabilityId,
) {
    let remap = |ty| match ty {
        c::Type::Record(id) => c::Type::Record(records[id.0]),
        c::Type::OptionalRecord(id) => c::Type::OptionalRecord(records[id.0]),
        scalar @ (c::Type::UInt(c::UInt::U32) | c::Type::Bool | c::Type::Str) => scalar,
        other => panic!("unexpected matches type {other:?}"),
    };
    for function in functions {
        function
            .parameters
            .iter_mut()
            .for_each(|ty| *ty = remap(*ty));
        function.result = remap(function.result);
        for block in &mut function.blocks {
            block
                .parameters
                .iter_mut()
                .for_each(|(_, ty)| *ty = remap(*ty));
            for instruction in &mut block.instructions {
                match &mut instruction.operation {
                    c::Operation::Record { record, .. }
                    | c::Operation::OptionalRecordNone(record) => *record = records[record.0],
                    c::Operation::Call { function, .. } => function.0 += start,
                    c::Operation::HostCall { capability, .. } => {
                        assert_eq!(capability.0, 0);
                        *capability = host;
                    }
                    c::Operation::Literal(_)
                    | c::Operation::Compare { .. }
                    | c::Operation::RecordField { .. }
                    | c::Operation::OptionalRecordSome(_) => {}
                    other => panic!("unexpected matches operation {other:?}"),
                }
            }
        }
    }
}

fn emit(unit: &c::CompilationUnit, targets: &HostTargets) -> String {
    let imports: Vec<_> = targets
        .imports
        .iter()
        .map(|target| HostImport {
            capability: target.capability,
            specifier: &target.specifier,
            exported_name: &target.exported_name,
        })
        .collect();
    let owned: Vec<_> = targets
        .owned_imports
        .iter()
        .map(|target| CheckedOwnedRecordImport {
            capability: target.capability,
            specifier: &target.specifier,
            exported_name: &target.exported_name,
        })
        .collect();
    let wire: Vec<_> = targets
        .wire_imports
        .iter()
        .map(|target| CheckedWireImport {
            capability: target.capability,
            specifier: &target.specifier,
            exported_name: &target.exported_name,
        })
        .collect();
    let fields: Vec<_> = targets
        .wire_fields
        .iter()
        .map(|field| WireFieldTarget {
            capability: field.capability,
            field: field.field,
        })
        .collect();
    let external = targets.external.as_ref().unwrap();
    let effects: Vec<_> = external
        .capabilities
        .iter()
        .map(|effect| effect.id)
        .collect();
    backend_js::lower_unit_with_external_targets(
        unit,
        &imports,
        &owned,
        Some(CheckedWireTargets {
            imports: &wire,
            fields: &fields,
        }),
        CheckedExternalTargets {
            roots: &external.roots,
            effects: &effects,
        },
    )
    .unwrap()
    .source()
    .into()
}

fn module(lowered: LoweredLlbc<'_>, profile: c::PointerWidth) -> (String, String) {
    let (program, capabilities, targets) = lowered.into_artifacts();
    let exports = ["mount", "on_event", "unmount"]
        .into_iter()
        .enumerate()
        .map(|(id, name)| c::Export {
            name: name.into(),
            function: c::FunctionId(id),
        })
        .collect();
    let unit = c::CompilationUnit::validate_with_external_hosts(
        program.functions,
        exports,
        profile,
        program.records,
        program.enums,
        capabilities,
        targets.external.clone().unwrap(),
    )
    .unwrap();
    (
        emit(&unit, &targets),
        crate::declarations::emit(&unit).unwrap(),
    )
}

fn read(path: &Path) -> Vec<u8> {
    fs::read(path).unwrap()
}
fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

#[test]
#[ignore = "requires retained unchanged TodoMVC LLBC, authorized browser bindings and replayed Aeneas certificates"]
fn aeneas_double_click_uses_the_real_live_renderer() {
    let folder = PathBuf::from(std::env::var_os("AENEAS_DOUBLE_CLICK_ARTIFACTS").unwrap());
    let plan: Value = serde_json::from_slice(&read(&folder.join("checked-inputs.json"))).unwrap();
    let input = |key: &str| {
        let bytes = read(Path::new(plan[key]["path"].as_str().unwrap()));
        assert_eq!(sha(&bytes), plan[key]["sha256"].as_str().unwrap(), "{key}");
        bytes
    };
    let llbc = input("llbc");
    let source: l::Source = serde_json::from_slice(&llbc).unwrap();
    let lean = input("lean");
    let bindings = input("bindings");
    let matches = input("matches");
    let private: Value = serde_json::from_slice(&input("private_unit")).unwrap();
    let exported: Value = serde_json::from_slice(&input("edit_body")).unwrap();
    let root_manifest = [
        "mount".to_owned(),
        "on_event".to_owned(),
        "unmount".to_owned(),
    ];
    let profile = source.translated.pointer_width().unwrap();
    let approved = crate::llbc_host_capabilities::resolve(&source, &bindings).unwrap();
    let assemble = || {
        lower_configured(
            &source,
            &root_manifest,
            profile,
            &approved,
            true,
            Some(&BTreeSet::from([0, 1, 2])),
            PrivateDependencies::default(),
        )
        .unwrap()
    };
    let mut lowered = assemble();
    let on_event = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some("on_event"))
        .unwrap();
    let witnessed = super::check(&source, on_event, &lowered.records, &approved).unwrap();
    let position = witnessed
        .dispatch
        .prefix
        .arms
        .iter()
        .position(|arm| arm.tag == witnessed.arms.begin.tag)
        .unwrap();
    let select = &lowered.functions[1].blocks[position];
    let c::Terminator::Branch { yes, .. } = &select.terminator else {
        panic!("checked dispatch");
    };
    let [arm] = lowered.functions[1].blocks[yes.target.0]
        .instructions
        .as_slice()
    else {
        panic!("checked arm call");
    };
    let c::Operation::Call {
        function: begin, ..
    } = arm.operation
    else {
        panic!("checked arm call");
    };
    let [gate, hit, miss] = lowered.functions[begin.0].blocks.as_slice() else {
        panic!("checked edit");
    };
    let [literal, call] = gate.instructions.as_slice() else {
        panic!("checked gate");
    };
    let c::Operation::Literal(c::Value::Str(selector)) = &literal.operation else {
        panic!("checked selector");
    };
    assert!(matches!(call.operation, c::Operation::Call { .. }));
    assert!(matches!(
        miss.instructions.as_slice(),
        [c::Instruction {
            operation: c::Operation::Literal(c::Value::Unit),
            ..
        }]
    ));
    assert_eq!(hit.instructions.len(), 5);

    let doc = &private["private_aeneas_result"];
    let entry = &doc["functions"][0];
    assert_eq!(entry["name"], EDIT);
    assert_eq!(entry["body"], exported);
    let app = entry["parameters"][0]["record"].as_u64().unwrap() as usize;
    assert_eq!(entry["result"]["record"], app);
    assert_eq!(doc["records"][app]["name"], "TodoMvcModel.App");
    let event = entry["parameters"][1]["record"].as_u64().unwrap() as usize;
    assert_eq!(doc["records"][event]["name"], EVENT);
    let model = witnessed.apply.render_model.field;
    let editing = witnessed.apply.render_editing.field;
    let fields = doc["records"][app]["fields"].as_array().unwrap();
    assert_eq!(fields[model]["name"], "model");
    assert_eq!(
        fields[editing],
        json!({"name": "editing", "ty": "optional_u32"})
    );
    let listeners = fields
        .iter()
        .position(|field| field["name"] == "listeners")
        .unwrap();
    for (key, original) in [
        (MATCHES, witnessed.arms.helpers.matches),
        (TARGET, witnessed.arms.helpers.target_id),
        (APPLY, witnessed.apply_declaration),
        (EDIT, witnessed.arms.begin.declaration),
    ] {
        let declaration = source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|dec| dec.def_id == original)
            .unwrap();
        let actual = declaration
            .item_meta
            .name
            .iter()
            .map(l::PathPart::ident)
            .collect::<Vec<_>>();
        assert_eq!(
            actual,
            [
                Some(source.translated.crate_name.as_str()),
                key.strip_prefix("TodoMvcModel.")
            ]
        );
    }
    assert!(exact_edit_schedule(
        &exported, app, model, listeners, selector
    ));
    let mut malformed = exported.clone();
    malformed[3][2][3][2][2][1][1] = json!(true);
    assert!(!exact_edit_schedule(
        &malformed, app, model, listeners, selector
    ));
    let mut malformed = exported.clone();
    malformed[3][2][3][2][2][0][2][0][2] = json!(listeners);
    assert!(!exact_edit_schedule(
        &malformed, app, model, listeners, selector
    ));

    let matches_doc: Value = serde_json::from_slice(&matches).unwrap();
    assert_eq!(matches_doc["source_target"], doc["source_target"]);
    let artifacts = aeneas_core::SourceArtifacts {
        module_name: "TodoDomLinked".into(),
        llbc: String::from_utf8(llbc).unwrap(),
        lean_module: String::from_utf8(lean).unwrap(),
    };
    assert_eq!(
        aeneas_core::source_profile(&matches, Some(&artifacts)).unwrap(),
        profile
    );
    let (mut helper, caps, bindings_out) = aeneas_core::lower_hosted_program(
        &matches,
        &[MATCHES.to_owned()],
        &source,
        &artifacts.lean_module,
        &bindings,
    )
    .unwrap();
    assert_eq!(helper.functions.len(), 3);
    assert_eq!(helper.records.len(), 2);
    assert!(helper.enums.is_empty());
    let [candidate] = caps.as_slice() else {
        panic!("only closest");
    };
    let [candidate_import] = bindings_out.imports.as_slice() else {
        panic!("only closest");
    };
    assert_eq!(candidate.name, "dom_closest");
    let browser = approved
        .iter()
        .find(|host| host.symbol == candidate.name)
        .unwrap();
    let host = lowered.records.host_signatures[&browser.declaration].capability;
    let actual_import = lowered
        .targets
        .imports
        .iter()
        .find(|import| import.capability == host)
        .unwrap();
    assert_eq!(lowered.capabilities[host.0], *candidate);
    assert_eq!(actual_import.specifier, candidate_import.specifier);
    assert_eq!(actual_import.exported_name, candidate_import.exported_name);
    let element = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .find(|decl| {
            decl.item_meta
                .name
                .iter()
                .map(l::PathPart::ident)
                .eq([Some("js_dom"), Some("Element")])
        })
        .unwrap();
    let map = [
        lowered.records.ids[&witnessed.dispatch.prefix.event_nominal],
        lowered.records.ids[&element.def_id],
    ];
    for (index, nominal) in [EVENT, ELEMENT].into_iter().enumerate() {
        assert_eq!(matches_doc["records"][index]["name"], nominal);
        assert_eq!(
            helper.records[index].fields,
            lowered.records.layouts[map[index].0].fields
        );
    }
    let start = lowered.functions.len();
    relocate_matches(&mut helper.functions, &map, start, host);
    // Only the verified begin-edit gate uses the genuine functional matches
    // helper in this scoped artifact. The renderer, store and App borrow use
    // the already checked live registry and retain their original IDs.
    let slot = &mut lowered.functions[begin.0].blocks[0].instructions[1].operation;
    let c::Operation::Call { function, .. } = slot else {
        unreachable!()
    };
    *function = c::FunctionId(start);
    lowered.functions.extend(helper.functions);
    let (script, declarations) = module(lowered, profile);
    let (llbc_script, llbc_declarations) = module(assemble(), profile);
    assert_ne!(script, llbc_script);
    assert_eq!(declarations, llbc_declarations);
    fs::write(folder.join("todo-dom.mjs"), script).unwrap();
    fs::write(folder.join("todo-dom.d.mts"), declarations).unwrap();
}
