use backend_js::{
    CheckedExternalTargets, HostImport, LoweringError, lower_unit, lower_unit_with_external_targets,
};
use core_ir::*;
use js_tooling::{GeneratedModule, analyse_module};
use std::{
    io::Write,
    process::{Command, Stdio},
};

const ROOT: RecordId = RecordId(0);
const ROW: RecordId = RecordId(1);
const RW: RecordAccess = RecordAccess::ReadWrite;
const RO: RecordAccess = RecordAccess::ReadOnly;
const ROOT_REF: Type = Type::External(ExternalType::Record {
    record: ROOT,
    access: RW,
});
const RO_VECTOR: Type = Type::External(ExternalType::Vector {
    element: ROW,
    access: RO,
});
const RO_ROW: Type = Type::External(ExternalType::Record {
    record: ROW,
    access: RO,
});
const USIZE: Type = Type::UInt(UInt::Usize);
const U32: Type = Type::UInt(UInt::U32);
const CAPTURE: HostCapabilityId = HostCapabilityId(0);
const BELOW: HostCapabilityId = HostCapabilityId(1);
const INDEX: HostCapabilityId = HostCapabilityId(2);
const SEND: HostCapabilityId = HostCapabilityId(3);
const SINK: HostCapabilityId = HostCapabilityId(4);
const EFFECTS: [HostCapabilityId; 4] = [CAPTURE, BELOW, INDEX, SEND];

fn host(result: usize, capability: HostCapabilityId, arguments: &[usize]) -> Instruction {
    Instruction {
        result: ValueId(result),
        operation: Operation::HostCall {
            capability,
            arguments: arguments.iter().copied().map(ValueId).collect(),
        },
    }
}

fn literal(result: usize, value: Value) -> Instruction {
    Instruction {
        result: ValueId(result),
        operation: Operation::Literal(value),
    }
}

fn block(
    parameters: &[(usize, Type)],
    instructions: Vec<Instruction>,
    terminator: Terminator,
) -> Block {
    Block {
        parameters: parameters
            .iter()
            .map(|&(id, ty)| (ValueId(id), ty))
            .collect(),
        instructions,
        terminator,
    }
}

fn function(index: u64, guard: bool) -> Function {
    let bound = literal(
        1,
        Value::UInt {
            ty: UInt::Usize,
            value: index,
        },
    );
    let blocks = if guard {
        vec![
            block(
                &[(0, ROOT_REF)],
                vec![bound, host(2, CAPTURE, &[0]), host(3, BELOW, &[2, 1])],
                Terminator::Branch {
                    condition: ValueId(3),
                    yes: Edge {
                        target: BlockId(1),
                        arguments: vec![ValueId(0), ValueId(1)],
                    },
                    no: Edge {
                        target: BlockId(2),
                        arguments: vec![],
                    },
                },
            ),
            block(
                &[(4, ROOT_REF), (5, USIZE)],
                vec![
                    host(6, CAPTURE, &[4]),
                    host(7, INDEX, &[6, 5]),
                    host(8, SEND, &[7]),
                ],
                Terminator::Return(ValueId(8)),
            ),
            block(
                &[],
                vec![literal(9, Value::Unit)],
                Terminator::Return(ValueId(9)),
            ),
        ]
    } else {
        vec![block(
            &[(0, ROOT_REF)],
            vec![
                bound,
                host(2, CAPTURE, &[0]),
                host(3, INDEX, &[2, 1]),
                host(4, SEND, &[3]),
            ],
            Terminator::Return(ValueId(4)),
        )]
    };
    Function {
        parameters: vec![ROOT_REF],
        result: Type::Unit,
        blocks,
    }
}

struct Fixture {
    profile: PointerWidth,
    functions: Vec<Function>,
    exports: Vec<Export>,
    records: Vec<RecordLayout>,
    hosts: Vec<HostCapability>,
    abi: ExternalAbi,
}

impl Fixture {
    fn validate(self) -> Result<CompilationUnit, UnitError> {
        CompilationUnit::validate_with_external_hosts(
            self.functions,
            self.exports,
            self.profile,
            self.records,
            vec![],
            self.hosts,
            self.abi,
        )
    }
}

fn max(profile: PointerWidth) -> u64 {
    match profile {
        PointerWidth::Bits32 => u64::from(u32::MAX),
        PointerWidth::Bits64 => u64::MAX,
    }
}

fn fixture(profile: PointerWidth) -> Fixture {
    let exports: Vec<_> = ["guarded", "wide", "wideGuarded"]
        .into_iter()
        .enumerate()
        .map(|(index, name)| Export {
            name: name.into(),
            function: FunctionId(index),
        })
        .collect();
    let roots = exports.iter().map(|export| export.function).collect();
    let effects = [
        ExternalEffect::CaptureVector {
            record: ROOT,
            field: 0,
            access: RO,
        },
        ExternalEffect::IndexBelowLength { element: ROW },
        ExternalEffect::IndexRecord {
            element: ROW,
            access: RO,
        },
        ExternalEffect::CallU32Field {
            record: ROW,
            field: 0,
            checked_host: SINK,
        },
    ];
    let hosts = [
        ("capture", vec![ROOT_REF], RO_VECTOR),
        ("below", vec![RO_VECTOR, USIZE], Type::Bool),
        ("index", vec![RO_VECTOR, USIZE], RO_ROW),
        ("forward", vec![RO_ROW], Type::Unit),
        ("sink", vec![U32], Type::Unit),
    ]
    .into_iter()
    .map(|(name, parameters, result)| HostCapability {
        name: name.into(),
        parameters,
        result,
    })
    .collect();
    Fixture {
        profile,
        functions: vec![
            function(1, true),
            function(max(profile), false),
            function(max(profile), true),
        ],
        exports,
        records: vec![
            RecordLayout {
                fields: vec![
                    RecordField {
                        name: "rows".into(),
                        ty: Type::Vector(VectorElement::Record(ROW)),
                    },
                    RecordField {
                        name: "ready".into(),
                        ty: Type::Bool,
                    },
                ],
            },
            RecordLayout {
                fields: vec![RecordField {
                    name: "raw".into(),
                    ty: U32,
                }],
            },
        ],
        hosts,
        abi: ExternalAbi {
            roots,
            capabilities: EFFECTS
                .into_iter()
                .zip(effects)
                .map(|(id, effect)| ExternalCapability { id, effect })
                .collect(),
        },
    }
}

fn lower(
    unit: &CompilationUnit,
    effects: &[HostCapabilityId],
) -> Result<GeneratedModule, LoweringError> {
    lower_unit_with_external_targets(
        unit,
        &[HostImport {
            capability: SINK,
            specifier: "./checked.mjs",
            exported_name: "sink",
        }],
        &[],
        None,
        CheckedExternalTargets {
            roots: &unit.external_abi().unwrap().roots,
            effects,
        },
    )
}

#[test]
fn capabilities_require_exact_pointer_width_type_and_vector_access() {
    let invalid = |id| UnitError::External(ExternalAbiError::InvalidCapability(id));
    let mut forged = fixture(PointerWidth::Bits32);
    forged.hosts[BELOW.0].parameters[1] = U32;
    assert_eq!(forged.validate().unwrap_err(), invalid(BELOW));
    let mut forged = fixture(PointerWidth::Bits64);
    forged.hosts[INDEX.0].parameters[1] = U32;
    assert_eq!(forged.validate().unwrap_err(), invalid(INDEX));
    let rw_vector = Type::External(ExternalType::Vector {
        element: ROW,
        access: RW,
    });
    let rw_row = Type::External(ExternalType::Record {
        record: ROW,
        access: RW,
    });
    let mut forged = fixture(PointerWidth::Bits64);
    forged.hosts[BELOW.0].parameters[0] = rw_vector;
    assert_eq!(forged.validate().unwrap_err(), invalid(BELOW));
    let mut forged = fixture(PointerWidth::Bits64);
    forged.hosts[INDEX.0].result = rw_row;
    assert_eq!(forged.validate().unwrap_err(), invalid(INDEX));
    let mut forged = fixture(PointerWidth::Bits64);
    forged.abi.capabilities[INDEX.0].effect = ExternalEffect::IndexRecord {
        element: ROOT,
        access: RO,
    };
    assert_eq!(forged.validate().unwrap_err(), invalid(INDEX));

    let mut writable = fixture(PointerWidth::Bits64);
    writable.abi.roots.truncate(1);
    writable.exports.truncate(1);
    let mut probe = function(1, false);
    probe.blocks[0].instructions[3] = literal(4, Value::Unit);
    writable.functions = vec![probe];
    writable.hosts[CAPTURE.0].result = rw_vector;
    writable.hosts[INDEX.0].parameters[0] = rw_vector;
    writable.hosts[INDEX.0].result = rw_row;
    writable.abi.capabilities[CAPTURE.0].effect = ExternalEffect::CaptureVector {
        record: ROOT,
        field: 0,
        access: RW,
    };
    writable.abi.capabilities[INDEX.0].effect = ExternalEffect::IndexRecord {
        element: ROW,
        access: RW,
    };
    let writable = writable.validate().unwrap();
    assert!(lower(&writable, &EFFECTS).is_ok());
}

fn handle(ty: Type, token: u64) -> Value {
    let Type::External(kind) = ty else {
        panic!("expected external type")
    };
    Value::External(ExternalHandle::new(kind, token))
}

struct Script {
    target_index: u64,
    captures: u64,
    events: Vec<&'static str>,
    fail_index: bool,
}

impl Host for Script {
    fn call(&mut self, capability: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
        let index = || Value::UInt {
            ty: UInt::Usize,
            value: self.target_index,
        };
        Ok(match capability.name.as_str() {
            "capture" => {
                assert_eq!(args, &[handle(ROOT_REF, 1)]);
                self.events.push("capture");
                self.captures += 1;
                handle(RO_VECTOR, self.captures)
            }
            "below" => {
                assert_eq!(args, &[handle(RO_VECTOR, 1), index()]);
                self.events.push("compare");
                Value::Bool(true)
            }
            "index" => {
                assert_eq!(args, &[handle(RO_VECTOR, 2), index()]);
                self.events.push("index");
                if self.fail_index {
                    return Err(HostFailure {
                        message: "original bounds observation error".into(),
                    });
                }
                handle(RO_ROW, 3)
            }
            "forward" => {
                self.events.push("forward");
                assert_eq!(args, &[handle(RO_ROW, 3)]);
                Value::Unit
            }
            _ => panic!("unexpected host call"),
        })
    }
}

#[test]
fn reference_host_gets_distinct_captures_and_the_same_full_width_index() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = fixture(profile).validate().unwrap();
        for fail_index in [false, true] {
            let mut host = Script {
                target_index: max(profile),
                captures: 0,
                events: vec![],
                fail_index,
            };
            let outcome = unit.execute_with_host(
                FunctionId(2),
                &[handle(ROOT_REF, 1)],
                100,
                &mut unit.record_storage(),
                &mut host,
            );
            if fail_index {
                assert_eq!(
                    outcome,
                    Err(ExecutionError::HostFailure {
                        capability: INDEX,
                        error: HostFailure {
                            message: "original bounds observation error".into()
                        },
                    })
                );
                assert_eq!(host.events, ["capture", "compare", "capture", "index"]);
            } else {
                assert_eq!(outcome, Ok(Value::Unit));
                assert_eq!(
                    host.events,
                    ["capture", "compare", "capture", "index", "forward"]
                );
            }
        }
    }
}

#[test]
fn oxc_live_index_order_bounds_width_aliases_and_errors_match_ordinary_js() {
    let script = r#"
import assert from 'node:assert/strict';
import {mkdtemp, rm, writeFile} from 'node:fs/promises';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
const expectedIndex = process.argv[1];
let source = '';
for await (const chunk of process.stdin) source += chunk;
const out = await mkdtemp(join(tmpdir(), 'live-vector-index-'));
try {
    const checked = join(out, 'checked.mjs');
    const subject = join(out, 'subject.mjs');
    await writeFile(checked, `
export const seen = [];
export function sink(raw) {
    if (!Number.isInteger(raw) || raw < 0 || raw > 0xffffffff) throw new TypeError('expected u32');
    seen.push(raw);
}`);
    await writeFile(subject, source);
    const {guarded,wide,wideGuarded} = await import(pathToFileURL(subject));
    const {seen} = await import(pathToFileURL(checked));

    function setup(views, trace) {
        let active = false, next = 0;
        return {
            get rows() {
                if (!active) return [{raw:0}];
                trace.push('capture'+next);
                return views[next++];
            },
            get ready() {active = true; return true;},
        };
    }
    const panic = error => error.constructor === Error && error.message === 'Rust panic';
    const trace = [];
    const header = {get length(){trace.push('header.length');return 2;}};
    const short = {get length(){trace.push('bounds.length');return 1;},
        get 1(){throw new Error('must check fresh length first');}};
    assert.throws(() => guarded(setup([header,short],trace)), panic);
    assert.deepEqual(trace.splice(0), ['capture0','header.length','capture1','bounds.length']);
    assert.deepEqual(seen, []);

    const nextRow = {raw:33};
    let row = {touched:0,get raw(){this.touched++;trace.push('selected.raw');return 7;}};
    const selected = row;
    const views = [header, {
        get length() {
            trace.push('bounds.length');
            views[1] = {get 1(){throw Error('must keep the captured array identity');}};
            return {[Symbol.toPrimitive](hint) {trace.push('bounds.'+hint);return NaN;}};
        },
        get 1(){trace.push('lookup.1');const saved=row;row=nextRow;return saved;},
    }];
    assert.equal(guarded(setup(views,trace)), undefined);
    assert.equal(row,nextRow);
    assert.equal(selected.touched,1);
    assert.deepEqual(trace.splice(0), [
        'capture0','header.length','capture1','bounds.length','bounds.number','lookup.1','selected.raw',
    ]);
    assert.deepEqual(seen.splice(0), [7]);
    assert.equal(guarded(setup([{get length(){trace.push('header.nan');return NaN;}}],trace)),undefined);
    assert.deepEqual(trace.splice(0), ['capture0','header.nan']);

    for (const at of ['header','bounds','index']) {
        const marker = new RangeError(at);
        const before = {get length(){trace.push('header.length');if(at==='header')throw marker;return 2;}};
        const lookup = {get length(){trace.push('bounds.length');if(at==='bounds')throw marker;return 2;},
            get 1(){trace.push('lookup.1');throw marker;}};
        assert.throws(() => guarded(setup([before,lookup],trace)), error => error === marker);
        const expected = ['capture0','header.length'];
        if(at!=='header') expected.push('capture1','bounds.length');
        if(at==='index') expected.push('lookup.1');
        assert.deepEqual(trace.splice(0), expected);
        assert.deepEqual(seen, []);
    }

    const max = BigInt(expectedIndex);
    const virtual = length => new Proxy({}, {get(_,key){
        trace.push(String(key));
        if (key === 'length') return length;
        assert.equal(key,expectedIndex);
        return {raw: 19};
    }});
    const number = Number;
    let conversions = 0;
    // Guard uses Number.isInteger, which remains identical. A compiler-inserted
    // Number(index) is observable here and would also round the 64-bit case.
    const forbiddenNumber = Object.assign(() => {conversions++;throw Error('index conversion');},
        {isInteger:number.isInteger});
    try {
        globalThis.Number = forbiddenNumber;
        assert.throws(() => wide(setup([virtual(max)],trace)), panic);
        assert.deepEqual(trace.splice(0), ['capture0','length']);
        assert.equal(wideGuarded(setup([virtual(max)],trace)), undefined);
        assert.deepEqual(trace.splice(0), ['capture0','length']);
        assert.equal(wide(setup([virtual(max+1n)],trace)), undefined);
        assert.deepEqual(trace.splice(0), ['capture0','length',expectedIndex]);
        assert.equal(wideGuarded(setup([virtual(max+1n), virtual(max+1n)],trace)), undefined);
        assert.deepEqual(trace.splice(0), ['capture0','length','capture1','length',expectedIndex]);
    } finally {
        globalThis.Number = number;
    }
    assert.equal(conversions,0);
    assert.deepEqual(seen, [19,19]);
} finally {
    await rm(out,{recursive:true,force:true});
}
"#;
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = fixture(profile).validate().unwrap();
        assert_eq!(
            lower_unit(&unit).unwrap_err(),
            LoweringError::UnsupportedSignature
        );
        assert_eq!(
            lower(&unit, &EFFECTS[..3]).unwrap_err(),
            LoweringError::InvalidExternalTargets
        );
        let generated = lower(&unit, &EFFECTS).unwrap();
        assert_eq!(
            &analyse_module(generated.source()).unwrap(),
            generated.scopes()
        );
        assert_eq!(generated.source(), lower(&unit, &EFFECTS).unwrap().source());
        let mut child = Command::new("node")
            .args([
                "--input-type=module",
                "-e",
                script,
                &max(profile).to_string(),
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(generated.source().as_bytes())
            .unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(
            out.status.success() && out.stderr.is_empty(),
            "{profile:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}
