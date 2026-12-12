//! Check original owned storage reading and restoration in the revised app.
use super::revised_todo_leaves_fixture::{data_url, function_body, inst, read};
use super::*;
use c::{Block, Export, Function, Operation, Terminator, Type, Value, ValueId};
use serde_json::{Value as Json, json};
use std::process::Command;
#[allow(dead_code)]
#[path = "../../../src/todo.rs"]
mod native_todo;
#[test]
#[ignore = "requires the revised TodoMVC LLBC and checked host bindings"]
fn revised_todo_owned_traversal() {
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let hosts =
        crate::llbc_host_capabilities::resolve(&source, &read("LLBC_REVISED_TODO_HOSTS")).unwrap();
    let id = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| {
            d.item_meta
                .name
                .iter()
                .map(l::PathPart::ident)
                .eq(["todomvc", "todo", "restore"].into_iter().map(Some))
        })
        .unwrap()
        .def_id;
    let lowered = lower_configured(
        &source,
        &[],
        source.translated.pointer_width().unwrap(),
        &hosts,
        true,
        None,
        PrivateDependencies {
            callees: &[id],
            hosts: &[],
        },
    )
    .unwrap();
    assert_eq!(lowered.capabilities.len(), 0);
    assert!(lowered.records.storage_plans[&id].owned_traversal.is_some());
    assert!(matches!(lowered.functions[0].result, Type::Record(_)));
    let (mut program, _, targets) = lowered.into_artifacts();
    assert!(
        targets.imports.is_empty()
            && targets.wire_fields.is_empty()
            && targets.wire_imports.is_empty()
    );
    let [
        Type::RecordRef {
            record: input,
            access: c::RecordAccess::ReadOnly,
        },
    ] = program.functions[0].parameters[..]
    else {
        panic!()
    };
    let Type::Record(output) = program.functions[0].result else {
        panic!()
    };
    let Type::Vector(c::VectorElement::Record(saved)) = program.records[input.0].fields[2].ty
    else {
        panic!()
    };
    let Type::Vector(c::VectorElement::Record(task)) = program.records[output.0].fields[0].ty
    else {
        panic!()
    };
    let Type::Enum(filter) = program.records[output.0].fields[2].ty else {
        panic!()
    };
    let adapter = c::FunctionId(program.functions.len());
    program.functions.push(Function {
        parameters: vec![Type::Record(input)],
        result: Type::Record(output),
        blocks: vec![Block {
            parameters: vec![(ValueId(0), Type::Record(input))],
            instructions: vec![
                inst(
                    1,
                    Operation::RecordAllocate {
                        value: ValueId(0),
                        access: c::RecordAccess::ReadOnly,
                    },
                ),
                inst(
                    2,
                    Operation::Call {
                        function: c::FunctionId(0),
                        arguments: vec![ValueId(1)],
                    },
                ),
            ],
            terminator: Terminator::Return(ValueId(2)),
        }],
    });
    let mut exports = vec![];
    let mut cases = vec![];
    let uint = |n: u32| Value::UInt {
        ty: c::UInt::U32,
        value: n.into(),
    };
    let mut rows = vec![];
    for (version, next_id, entries) in [
        (1, 1, vec![]),
        (1, 7, vec![(1, false, " 🚢  "), (6, true, "é\0あ")]),
        (0, 7, vec![(1, false, "version")]),
        (1, 0, vec![]),
        (1, 2, vec![(2, false, "equal")]),
        (1, 8, vec![(0, false, "zero")]),
        (1, 8, vec![(2, false, "first"), (2, true, "duplicate")]),
        (1, 8, vec![(3, true, "one"), (2, true, "out of order")]),
        (1, 8, vec![(1, false, "x"), (2, true, "\u{2003}\n")]),
        (1, u32::MAX, vec![(u32::MAX - 1, true, "max")]),
    ] {
        let snapshot = native_todo::Snapshot {
            version,
            next_id,
            tasks: entries
                .iter()
                .map(|&(id, completed, title)| native_todo::SavedTask {
                    id,
                    completed,
                    title: title.to_string(),
                })
                .collect(),
        };
        let model = native_todo::restore(&snapshot);
        let argument = Value::record(
            input,
            vec![
                uint(version),
                uint(next_id),
                Value::vector(
                    c::VectorElement::Record(saved),
                    snapshot
                        .tasks
                        .iter()
                        .map(|t| {
                            Value::record(
                                saved,
                                vec![
                                    uint(t.id),
                                    Value::Bool(t.completed),
                                    Value::String(t.title.as_str().into()),
                                ],
                            )
                        })
                        .collect(),
                ),
            ],
        );
        let expected = Value::record(
            output,
            vec![
                Value::vector(
                    c::VectorElement::Record(task),
                    model
                        .tasks
                        .iter()
                        .map(|t| {
                            Value::record(
                                task,
                                vec![
                                    uint(t.id),
                                    Value::Bool(t.done),
                                    Value::String(t.title.as_str().into()),
                                ],
                            )
                        })
                        .collect(),
                ),
                uint(model.next_id),
                Value::Enum {
                    layout: filter,
                    discriminant: model.filter as u32,
                },
            ],
        );
        cases.push((argument, expected));
        // Materialize the same private input in Core. The external ABI
        // intentionally has no general record argument decoder.
        let mut instructions = vec![];
        let mut emit = |op| {
            let id = instructions.len();
            instructions.push(inst(id, op));
            ValueId(id)
        };
        let mut vector = emit(Operation::VectorEmpty(c::VectorElement::Record(saved)));
        for item in &snapshot.tasks {
            let id = emit(Operation::Literal(uint(item.id)));
            let flag = emit(Operation::Literal(Value::Bool(item.completed)));
            let text = emit(Operation::Literal(Value::Str(item.title.as_str().into())));
            let string = emit(Operation::StringFromStr(text));
            let value = emit(Operation::Record {
                record: saved,
                fields: vec![id, flag, string],
            });
            vector = emit(Operation::VectorAppend { vector, value });
        }
        let ver = emit(Operation::Literal(uint(version)));
        let next = emit(Operation::Literal(uint(next_id)));
        let owner = emit(Operation::Record {
            record: input,
            fields: vec![ver, next, vector],
        });
        let result = emit(Operation::Call {
            function: adapter,
            arguments: vec![owner],
        });
        exports.push(Export {
            name: format!("sample{}", rows.len()),
            function: c::FunctionId(program.functions.len()),
        });
        program.functions.push(Function {
            parameters: vec![],
            result: Type::Record(output),
            blocks: vec![Block {
                parameters: vec![],
                instructions,
                terminator: Terminator::Return(result),
            }],
        });
        rows.push(json!([{"version":version,"next_id":next_id,"tasks":snapshot.tasks.iter()
             .map(|t|json!({"id":t.id,"completed":t.completed,"title":t.title})).collect::<Vec<_>>()},
            {"next_id":model.next_id,"filter":model.filter as u32,"tasks":model.tasks.iter()
             .map(|t|json!({"id":t.id,"done":t.done,"title":t.title})).collect::<Vec<_>>()}]));
    }
    let unit = c::CompilationUnit::validate_with_layouts(
        program.functions,
        exports,
        c::Boundary::CheckedRustScalars,
        source.translated.pointer_width().unwrap(),
        program.records,
        program.enums,
    )
    .unwrap();
    for (i, (argument, expected)) in cases.into_iter().enumerate() {
        assert_eq!(unit.execute(adapter, &[argument], 5000).unwrap(), expected);
        assert_eq!(
            unit.execute(unit.exports()[i].function, &[], 5000).unwrap(),
            expected
        );
    }
    let generated = backend_js::lower_unit(&unit).unwrap();
    assert_eq!(
        generated.source(),
        backend_js::lower_unit(&unit).unwrap().source()
    );
    let script = r#"
        import assert from 'node:assert/strict';
        const samples=await import(process.argv[1]);
        for(const [i,[,expected]] of JSON.parse(process.argv[2]).entries()){
            const run=samples["sample"+i];
            assert.deepEqual(run(),expected);
            assert.deepEqual(run(),expected);
        }
    "#;
    let output = Command::new("node")
        .args(["--input-type=module", "-e", script])
        .args([data_url(generated.source()), json!(rows).to_string()])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
            .lines()
            .filter(|line| !line.contains("data:text/javascript,"))
            .take(18)
            .collect::<Vec<_>>()
            .join("\n")
    );
}

#[test]
#[ignore = "requires the revised TodoMVC LLBC and generated bindings"]
fn revised_todo_checked_read_scope() {
    let original: Json = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let bindings = read("LLBC_REVISED_TODO_HOSTS");
    let plan = |document: Json| -> Result<()> {
        let source: l::Source = serde_json::from_value(document).unwrap();
        let hosts = crate::llbc_host_capabilities::resolve(&source, &bindings)?;
        let records = source_records(&source, source.translated.pointer_width()?, &hosts, true)?;
        let member = |path: &[&str]| {
            source
                .translated
                .fun_decls
                .iter()
                .flatten()
                .find(|d| {
                    d.item_meta
                        .name
                        .iter()
                        .map(l::PathPart::ident)
                        .eq(path.iter().copied().map(Some))
                })
                .unwrap()
                .def_id
        };
        let root = member(&["todomvc", "load"]);
        let callee = member(&["todomvc", "todo", "restore"]);
        let proof = crate::llbc_storage_plan::analyze_for_lowering_with_suffixes(
            &source,
            &[root],
            &BTreeMap::new(),
            &BTreeSet::new(),
            crate::llbc_storage_plan::FieldTypes::shared(&records),
            &BTreeSet::new(),
        )?;
        assert!(
            proof
                .functions
                .iter()
                .any(|p| p.declaration == root && p.owned_reader && p.callees.contains(&callee))
        );
        assert!(
            proof
                .functions
                .iter()
                .any(|p| p.declaration == callee && p.owned_traversal.is_some())
        );
        Ok(())
    };
    plan(original.clone()).unwrap();

    let mut impure = original.clone();
    let key = function_body(&mut impure, &["todomvc", "storage_key"]);
    key.insert(1, key[1].clone());
    assert!(
        plan(impure)
            .unwrap_err()
            .contains("closed promoted literal")
    );

    let mut escaped = original.clone();
    let read = function_body(&mut escaped, &["todomvc", "load"]);
    let branch = read[4]["kind"]["Switch"]["branches"][1]["statements"]
        .as_array_mut()
        .unwrap();
    branch.insert(5, branch[4].clone());
    assert!(plan(escaped).unwrap_err().contains("fresh shared loan"));

    let mut changed = original.clone();
    let read = function_body(&mut changed, &["todomvc", "load"]);
    read[8]["kind"]["Switch"]["branches"][1]["statements"][12]["kind"]["Drop"]["fn_ptr"]["generics"]
        ["types"] = json!([{}]);
    assert!(
        plan(changed)
            .unwrap_err()
            .contains("exact generated drop instantiation")
    );

    let mut changed = original.clone();
    let read = function_body(&mut changed, &["todomvc", "load"]);
    read[10]["kind"]["Switch"]["branches"][1]["statements"][9]["kind"]["Drop"]["kind"] =
        json!("Unconditional");
    assert!(
        plan(changed)
            .unwrap_err()
            .contains("exact generated drop instantiation")
    );

    let mut changed = original.clone();
    let body = function_body(&mut changed, &["todomvc", "todo", "restore"]);
    body[4]["kind"]["Assign"][1]["Use"][0]["Copy"][1] = Json::Null;
    assert!(
        plan(changed)
            .unwrap_err()
            .contains("closed readonly receiver")
    );

    let mut changed = original;
    let body = function_body(&mut changed, &["todomvc", "todo", "restore"]);
    let step=body[8].pointer_mut("/kind/Switch/branches/1/statements/6/kind/Switch/branches/1/statements/12/kind/Loop/statements/18/kind/Assign/1/Ref").unwrap();
    step["kind"] = json!("Mut");
    assert!(
        plan(changed)
            .unwrap_err()
            .contains("immutable vector borrow")
    );
}
