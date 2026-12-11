use core_ir::*;
#[path = "../../crates/core-ir/tests/support/records.rs"]
mod fixture;
#[test]
fn declaration_aliases_are_hygienic_and_names_are_data() {
    let unit = fixture::unit();
    let d = llbc_emit_js::declarations::emit(&unit).unwrap();
    assert!(d.contains("type $Record0 = { \"before\": $Record1"));
    assert!(d.contains("export function snapshot(p0: number, p1: boolean): $Record0;"));
    let unit = CompilationUnit::validate_with_records(
        fixture::functions(),
        vec![Export {
            name: "$Record0".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        fixture::layouts(),
    )
    .unwrap();
    let d = llbc_emit_js::declarations::emit(&unit).unwrap();
    assert!(d.contains("type $Record0$ ="));
    assert!(d.contains("export function $Record0(p0: number, p1: boolean): $Record0$;"));
    let mut layouts = fixture::layouts();
    layouts[1].fields[0].name = "x\"; arbitrary();\n".into();
    let unit = CompilationUnit::validate_with_records(
        fixture::functions(),
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        layouts,
    )
    .unwrap();
    assert!(
        llbc_emit_js::declarations::emit(&unit)
            .unwrap()
            .contains("\"x\\\"; arbitrary();\\n\": number")
    );
    let unit = CompilationUnit::validate_with_records(
        fixture::functions(),
        vec![Export {
            name: "run; arbitrary()".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        fixture::layouts(),
    )
    .unwrap();
    assert!(llbc_emit_js::declarations::emit(&unit).is_err());
}

#[test]
fn keyword_exports_use_collision_free_private_declarations() {
    let names = [
        "default",
        "$Export0",
        "class",
        "$Record0",
        "$Export0$",
        "await",
        "eval",
        "arguments",
    ];
    let unit = CompilationUnit::validate_with_records(
        fixture::functions(),
        names
            .into_iter()
            .map(|name| Export {
                name: name.into(),
                function: FunctionId(0),
            })
            .collect(),
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        fixture::layouts(),
    )
    .unwrap();
    let declarations = llbc_emit_js::declarations::emit(&unit).unwrap();
    assert!(declarations.contains("type $Record0$ ="));
    assert!(
        declarations.contains("declare function $Export0$$(p0: number, p1: boolean): $Record0$;")
    );
    assert!(declarations.contains("export { $Export0$$ as default };"));
    assert!(declarations.contains("export function $Export0(p0: number, p1: boolean): $Record0$;"));
    assert!(declarations.contains("export { $Export2 as class };"));
    let module = backend_js::lower_unit(&unit).unwrap();
    assert!(
        module.scopes().unresolved.iter().all(|name| [
            "Number",
            "RangeError",
            "TypeError",
            "Error"
        ]
        .contains(&name.as_str()))
    );
}

#[test]
fn core_array_types_do_not_invent_public_typescript_admission() {
    let array = Type::Array {
        element: UInt::U32,
        length: 0,
    };
    let function = Function {
        parameters: vec![array],
        result: array,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), array)],
            instructions: vec![],
            terminator: Terminator::Return(ValueId(0)),
        }],
    };
    let unit = CompilationUnit::validate(
        vec![function],
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
    )
    .unwrap();
    assert!(
        llbc_emit_js::declarations::emit(&unit)
            .unwrap_err()
            .contains("array")
    );
}
