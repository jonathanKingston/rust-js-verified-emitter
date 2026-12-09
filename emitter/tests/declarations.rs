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
