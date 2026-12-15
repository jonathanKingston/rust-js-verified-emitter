use super::*;
use crate::llbc_unit::{
    PrivateDependencies, lower_configured,
    revised_todo_leaves_fixture::{data_url, inst},
};
use c::{Operation as Op, Type, ValueId as V};
use std::{
    io::Write,
    process::{Command, Stdio},
};

fn program(source: &l::Source, bindings: &[u8]) -> Result<String> {
    let profile = source.translated.pointer_width()?;
    let approved = crate::llbc_host_capabilities::resolve(source, bindings)?;
    let records = source_records(source, profile, &approved, true)?;
    let root = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|f| f.item_meta.name.last().and_then(l::PathPart::ident) == Some("mount"))
        .unwrap();
    let plan = registration::check(source, root, &records, bindings)?;
    let group = Registered::check(source, &plan, &records, &approved)?;
    let helpers = &group.arms.helpers;
    let (closest, present, target) = (helpers.closest, helpers.matches, helpers.target_id);
    let mut out = lower_configured(
        source,
        &[],
        profile,
        &approved,
        true,
        None,
        PrivateDependencies {
            callees: &[closest, present, target],
            hosts: &[],
        },
    )?;
    let mut exports = vec![];
    for (name, id, selector) in [("present", present, true), ("target", target, false)] {
        let callee = &out.calls[&id];
        let Type::RecordRef { record, access: RO } = callee.parameters[0] else {
            panic!()
        };
        let mut instructions = vec![
            inst(
                1,
                Op::Record {
                    record,
                    fields: vec![V(0)],
                },
            ),
            inst(
                2,
                Op::RecordAllocate {
                    value: V(1),
                    access: RO,
                },
            ),
        ];
        let mut args = vec![V(2)];
        if selector {
            instructions.push(inst(3, Op::Literal(c::Value::Str(".é🚀".into()))));
            args.push(V(3));
        }
        instructions.push(inst(
            4,
            Op::Call {
                function: callee.function,
                arguments: args,
            },
        ));
        exports.push(c::Export {
            name: name.into(),
            function: c::FunctionId(out.functions.len()),
        });
        out.functions.push(c::Function {
            parameters: vec![U32],
            result: callee.result,
            blocks: vec![c::Block {
                parameters: vec![(V(0), U32)],
                instructions,
                terminator: c::Terminator::Return(V(4)),
            }],
        });
    }
    let (p, cap, targets) = out.into_artifacts();
    let unit = c::CompilationUnit::validate_with_hosts(
        p.functions,
        exports,
        c::Boundary::CheckedRustScalars,
        profile,
        p.records,
        p.enums,
        cap,
    )
    .unwrap();
    let url = data_url(
        "export const dom_closest=(...a)=>globalThis.lookup(...a), dom_get_id=(...a)=>globalThis.getId(...a);",
    );
    assert_eq!(targets.imports.len(), 2);
    let imports = targets
        .imports
        .iter()
        .map(|t| backend_js::HostImport {
            capability: t.capability,
            specifier: &url,
            exported_name: &t.exported_name,
        })
        .collect::<Vec<_>>();
    Ok(backend_js::lower_unit_with_host_imports(&unit, &imports)
        .unwrap()
        .source()
        .to_owned())
}

#[test]
#[ignore = "requires the revised LLBC and generated host bindings"]
fn revised_todo_selector_calls() {
    let input = read("LLBC_REVISED_TODO");
    let bindings = read("LLBC_REVISED_TODO_HOSTS");
    let code = program(&serde_json::from_slice(&input).unwrap(), &bindings).unwrap();
    assert_eq!(
        code,
        program(&serde_json::from_slice(&input).unwrap(), &bindings).unwrap()
    );
    let script = r#"
        import assert from 'node:assert/strict';
        let code='';
        for await(const chunk of process.stdin)code+=chunk;
        const {present,target}=await import('data:text/javascript,'+encodeURIComponent(code));
        const failure={}, denied={err:{name:"SyntaxError"}};
        for(const [run,selector] of [[present,'.é🚀'],[target,'li[data-id]']]){
            const calls=[];
            let answer,number;
            globalThis.lookup=(...a)=>{calls.push(a);if(answer===failure)throw failure;return answer};
            globalThis.getId=(...a)=>{calls.push(a);if(number===failure)throw failure;return number};
            for(answer of [{ok:0},denied,{ok:97},{ok:4294967295}])for(number of [0,36,4294967295]){
                const expected=[[21,selector]];
                if(run===target&&answer.ok)expected.push([answer.ok]);
                assert.deepEqual(run(21),run===present ? !!answer.ok : answer.ok&&number ? {value:number}:null);
                assert.deepEqual(calls,expected);
                calls.length=0;
            }
            answer=failure;
            assert.throws(()=>run(21),e=>e===failure);
            if(run===target){
                answer={ok:77};number=failure;
                assert.throws(()=>run(21),e=>e===failure);
            }
            for(answer of [{ok:-1},{ok:2**32},{ok:'3'},{err:{name:2}},{ok:1,err:{name:'x'}}]){
                calls.length=0;
                assert.throws(()=>run(21),e=>e instanceof TypeError||e instanceof RangeError);
                assert.deepEqual(calls,[[21,selector]]);
            }
        }
    "#;
    let mut child = Command::new("node")
        .args(["--input-type=module", "-e", script])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(code.as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
}

#[test]
#[ignore = "requires the revised LLBC and generated host bindings"]
fn revised_todo_selector_refusals() {
    let mut source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let bindings = read("LLBC_REVISED_TODO_HOSTS");
    let find = |method| {
        source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|f| {
                f.item_meta.name.last().and_then(l::PathPart::ident) == Some("closest")
                    && f.src.get("InherentImpl").is_some() == method
            })
            .unwrap()
            .def_id
    };
    let wrapper = find(false);
    let method = find(true);
    let evaluate = |input: &l::Source| {
        let profile = input.translated.pointer_width()?;
        let approved = crate::llbc_host_capabilities::resolve(input, &bindings)?;
        let records = source_records(input, profile, &approved, true)?;
        crate::scalar_core::readonly_host_leaf::lookup::checked(
            input,
            input.translated.fun_decls[wrapper].as_ref().unwrap(),
            &records,
        )
        .map(|_| ())
    };
    evaluate(&source).unwrap();
    for (decl, row, path, changed) in [
        (
            wrapper,
            6,
            "/Call/call/func/Regular/kind/Fun",
            json!(wrapper),
        ),
        (wrapper, 6, "/Call/call/args/0/Move/kind/Local", json!(1)),
        (
            wrapper,
            9,
            "/Switch/branches/0/statements/1/kind/Assign/1/Use/0/Move/kind/Projection/1/Field/0",
            json!(1),
        ),
        (
            wrapper,
            9,
            "/Switch/branches/1/statements/0/kind/Assign/1/Aggregate/0/Adt/1",
            json!(1),
        ),
        (
            wrapper,
            10,
            "/Drop/on_unwind/statements/0/kind/StorageDead",
            json!(1),
        ),
        (method, 3, "/Assign/1/Use/0/Copy/1", json!({})),
        (
            method,
            5,
            "/Assign/1/Ref/ptr_metadata/Read/kind/Projection/0/kind/Local",
            json!(1),
        ),
        (
            method,
            6,
            "/Call/call/func/Regular/kind/Fun",
            json!(wrapper),
        ),
        (method, 9, "/Switch/data/fallback", json!(1)),
        (
            method,
            9,
            "/Switch/branches/0/statements/5/kind/Call/call/func/Regular/kind/Fun",
            json!(method),
        ),
        (
            method,
            9,
            "/Switch/branches/0/statements/5/kind/Call/on_unwind/statements/0/kind/Drop/place/kind/Local",
            json!(7),
        ),
        (
            method,
            9,
            "/Switch/branches/1/statements/4/kind/Assign/1/Aggregate/1/0/Move/kind/Local",
            json!(9),
        ),
        (
            method,
            9,
            "/Switch/branches/1/statements/5/kind/Drop/on_unwind/statements/0/kind/Drop/place/kind/Local",
            json!(3),
        ),
        (method, 10, "/Drop/place/kind/Local", json!(1)),
    ] {
        let original = source.translated.fun_decls[decl]
            .as_ref()
            .unwrap()
            .body
            .clone();
        let mut modified = original.clone();
        let slot = modified["Structured"]["body"]["statements"][row]["kind"]
            .pointer_mut(path)
            .unwrap_or_else(|| panic!("missing {path}"));
        assert_ne!(*slot, changed);
        *slot = changed;
        source.translated.fun_decls[decl].as_mut().unwrap().body = modified;
        assert!(evaluate(&source).is_err(), "accepted {path}");
        source.translated.fun_decls[decl].as_mut().unwrap().body = original;
    }
}
