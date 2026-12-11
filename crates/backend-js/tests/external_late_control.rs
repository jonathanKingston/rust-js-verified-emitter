use backend_js::{CheckedExternalTargets, HostImport, lower_unit_with_external_targets};
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};

const RECORD: RecordId = RecordId(0);
const ROOT: FunctionId = FunctionId(0);
const LIVE: Type = Type::External(ExternalType::Record {
    record: RECORD,
    access: RecordAccess::ReadWrite,
});
const FLAG: Type = Type::External(ExternalType::DataObservation {
    record: RECORD,
    field: 0,
});
const MODE: Type = Type::External(ExternalType::DataObservation {
    record: RECORD,
    field: 1,
});
const ENUM: EnumId = EnumId(0);
const REPORT: HostCapabilityId = HostCapabilityId(0);
const CHECK: HostCapabilityId = HostCapabilityId(1);

fn host(name: &str, parameters: Vec<Type>, result: Type) -> HostCapability {
    HostCapability {
        name: name.into(),
        parameters,
        result,
    }
}

fn op(value: usize, operation: Operation) -> Instruction {
    Instruction {
        result: ValueId(value),
        operation,
    }
}

fn call(value: usize, capability: usize, args: &[usize]) -> Instruction {
    op(
        value,
        Operation::HostCall {
            capability: HostCapabilityId(capability),
            arguments: args.iter().copied().map(ValueId).collect(),
        },
    )
}

fn unit(forward: Type, expected_enum: EnumId) -> Result<CompilationUnit, UnitError> {
    let access = RecordAccess::ReadWrite;
    let contracts = [
        (
            host("flag", vec![LIVE], FLAG),
            ExternalEffect::ReadDataField {
                record: RECORD,
                field: 0,
                access,
            },
        ),
        (
            host("mode", vec![LIVE], MODE),
            ExternalEffect::ReadDataField {
                record: RECORD,
                field: 1,
                access,
            },
        ),
        (
            host("truthy", vec![FLAG], Type::Bool),
            ExternalEffect::TruthyBool {
                record: RECORD,
                field: 0,
            },
        ),
        (
            host("equals", vec![FLAG, Type::Bool], Type::Bool),
            ExternalEffect::EqualsBool {
                record: RECORD,
                field: 0,
            },
        ),
        (
            host("match", vec![MODE, Type::Enum(expected_enum)], Type::Bool),
            ExternalEffect::MatchesEnum {
                record: RECORD,
                field: 1,
            },
        ),
        (
            host("forward", vec![forward], Type::Unit),
            ExternalEffect::CallObservedPrimitive {
                checked_host: CHECK,
            },
        ),
    ];
    let mut hosts = vec![
        host("report", vec![Type::Bool; 3], Type::Unit),
        host("checked_bool", vec![Type::Bool], Type::Unit),
    ];
    let mut effects = vec![];
    for (signature, effect) in contracts {
        effects.push(ExternalCapability {
            id: HostCapabilityId(hosts.len()),
            effect,
        });
        hosts.push(signature);
    }
    let function = Function {
        parameters: vec![LIVE],
        result: Type::Unit,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), LIVE)],
            instructions: vec![
                call(1, 2, &[0]),
                call(2, 3, &[0]),
                call(3, 4, &[1]),
                op(4, Operation::Literal(Value::Bool(true))),
                call(5, 5, &[1, 4]),
                op(
                    6,
                    Operation::EnumConstruct {
                        layout: ENUM,
                        discriminant: 1,
                    },
                ),
                call(7, 6, &[2, 6]),
                call(8, 0, &[3, 5, 7]),
                call(9, 7, &[1]),
            ],
            terminator: Terminator::Return(ValueId(9)),
        }],
    };
    let field = |name: &str, ty| RecordField {
        name: name.into(),
        ty,
    };
    CompilationUnit::validate_with_external_hosts(
        vec![function],
        vec![Export {
            name: "test_mode".into(),
            function: ROOT,
        }],
        PointerWidth::Bits64,
        vec![RecordLayout {
            fields: vec![
                field("done", Type::Bool),
                field("mode", Type::Enum(ENUM)),
                field("end", Type::Bool),
            ],
        }],
        vec![
            EnumLayout {
                discriminants: vec![0, 1]
            };
            2
        ],
        hosts,
        ExternalAbi {
            roots: vec![ROOT],
            capabilities: effects,
        },
    )
}

#[test]
fn rejects_wrong_nominal_enum_and_raw_field_for_bool_host() {
    assert!(unit(MODE, ENUM).is_err());
    assert!(unit(FLAG, EnumId(1)).is_err());
}

#[test]
fn distinguishes_truthiness_strict_matching_and_checked_forwarding() {
    let unit = unit(FLAG, ENUM).unwrap();
    let effects = [2, 3, 4, 5, 6, 7].map(HostCapabilityId);
    let target = || CheckedExternalTargets {
        roots: &[ROOT],
        effects: &effects,
    };
    let specifier = "data:text/javascript,export function report(a,b,c){globalThis.report(a,b,c)};export function check(v){globalThis.check(v)}";
    let report = || HostImport {
        capability: REPORT,
        specifier,
        exported_name: "report",
    };
    let check = HostImport {
        capability: CHECK,
        specifier,
        exported_name: "check",
    };
    assert!(lower_unit_with_external_targets(&unit, &[report()], &[], None, target()).is_err());
    let generated =
        lower_unit_with_external_targets(&unit, &[report(), check], &[], None, target()).unwrap();
    let script = r#"
        import assert from 'node:assert/strict';
        let source = '';
        for await (const chunk of process.stdin) source += chunk;
        const {test_mode: run} = await import('data:text/javascript,' + encodeURIComponent(source));
        const trace = [];
        const thrown = new TypeError('checked bool');
        globalThis.report = (...args) => {trace.push(args);};
        globalThis.check = value => {
            trace.push(value);
            if (typeof value !== 'boolean') throw thrown;
        };
        function input(flag, mode) {
            let entered = false;
            return {
                get done() {return entered ? flag : false;},
                get mode() {return entered ? mode : 0;},
                get end() {entered = true; return false;},
            };
        }
        run(input(true, 1));
        assert.deepEqual(trace.splice(0), [[true, true, true], true]);
        run(input(false, 1n));
        assert.deepEqual(trace.splice(0), [[false, false, false], false]);
        assert.throws(() => run(input('true', '1')), error => error === thrown);
        assert.deepEqual(trace.splice(0), [[true, false, false], 'true']);
        assert.throws(() => run(input(0, 1)), error => error === thrown);
        assert.deepEqual(trace, [[false, false, true], 0]);
    "#;
    let mut child = Command::new("node")
        .args(["--input-type=module", "--eval", script])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(generated.source().as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
}
