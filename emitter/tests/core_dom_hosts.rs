//! Every js-dom member the policy admits for Core lowers through Oxc as a
//! checked import from `./dom-checked.mjs`; every refusal names a dependency.
use core_ir::*;
use serde_json::Value as Json;

fn table() -> serde_json::Map<String, Json> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/CORE-DOM-HOSTS.json");
    let Json::Object(table) =
        serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
    else {
        panic!("object table");
    };
    table
}

fn contract(value: &Json) -> String {
    value.as_str().unwrap().to_owned()
}

#[test]
fn admitted_dom_members_lower_to_checked_core_imports() {
    let mut hosts = vec![];
    let mut functions = vec![];
    let mut exports = vec![];
    for (symbol, entry) in table() {
        let Some(core) = entry.get("core") else {
            let needs = entry["needs"].as_str().unwrap();
            assert!(
                ["strings", "numbers", "option", "result"].contains(&needs),
                "{symbol}: {needs}"
            );
            continue;
        };
        let params: Vec<String> = core[0].as_array().unwrap().iter().map(contract).collect();
        let borrowed: Vec<&str> = params.iter().map(String::as_str).collect();
        let capability =
            HostCapability::from_contract(&symbol, &borrowed, &contract(&core[1])).unwrap();
        // One exported wrapper per member: forward its arguments, return its result.
        let ids: Vec<_> = (0..capability.parameters.len()).map(ValueId).collect();
        let result = ValueId(ids.len());
        functions.push(Function {
            parameters: capability.parameters.clone(),
            result: capability.result,
            blocks: vec![Block {
                parameters: ids
                    .iter()
                    .copied()
                    .zip(capability.parameters.clone())
                    .collect(),
                instructions: vec![Instruction {
                    result,
                    operation: Operation::HostCall {
                        capability: HostCapabilityId(hosts.len()),
                        arguments: ids,
                    },
                }],
                terminator: Terminator::Return(result),
            }],
        });
        exports.push(Export {
            name: symbol,
            function: FunctionId(exports.len()),
        });
        hosts.push(capability);
    }
    assert!(hosts.len() >= 30, "scalar js-dom members stay admitted");
    let unit = CompilationUnit::validate_with_hosts(
        functions,
        exports,
        Boundary::CheckedRustScalars,
        PointerWidth::Bits32,
        vec![],
        vec![],
        hosts.clone(),
    )
    .unwrap();
    let imports: Vec<_> = hosts
        .iter()
        .enumerate()
        .map(|(index, host)| backend_js::HostImport {
            capability: HostCapabilityId(index),
            specifier: "./dom-checked.mjs",
            exported_name: &host.name,
        })
        .collect();
    let module = backend_js::lower_unit_with_host_imports(&unit, &imports).unwrap();
    for host in &hosts {
        assert!(
            module
                .source()
                .contains(&format!("import {{ {} as ", host.name)),
            "{}",
            host.name
        );
    }
}
