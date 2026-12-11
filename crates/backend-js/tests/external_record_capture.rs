use backend_js::{
    CheckedExternalTargets, HostImport, LoweringError, lower_unit, lower_unit_with_external_targets,
};
use core_ir::*;
use js_tooling::{GeneratedModule, analyse_module};
use std::{
    io::Write,
    process::{Command, Stdio},
};

const ROOT: FunctionId = FunctionId(0);
const OUTER: RecordId = RecordId(0);
const CHILD: RecordId = RecordId(1);
const ENTRY: RecordId = RecordId(2);
const RW: RecordAccess = RecordAccess::ReadWrite;
const RO: RecordAccess = RecordAccess::ReadOnly;
const U32: Type = Type::UInt(UInt::U32);
const EFFECTS: [HostCapabilityId; 3] = [
    HostCapabilityId(0),
    HostCapabilityId(1),
    HostCapabilityId(2),
];
const SINK: HostCapabilityId = HostCapabilityId(3);

fn unit() -> CompilationUnit {
    let reference = |record, access| Type::External(ExternalType::Record { record, access });
    let outer = reference(OUTER, RW);
    let child = reference(CHILD, RW);
    let entry = reference(ENTRY, RO);
    let layout = |fields: &[(&str, Type)]| RecordLayout {
        fields: fields
            .iter()
            .map(|&(name, ty)| RecordField {
                name: name.into(),
                ty,
            })
            .collect(),
    };
    let capabilities = [
        ("capture_child", outer, child),
        ("capture_entry", child, entry),
        ("consume_entry", entry, Type::Unit),
        ("sink", U32, Type::Unit),
    ]
    .into_iter()
    .map(|(name, parameter, result)| HostCapability {
        name: name.into(),
        parameters: vec![parameter],
        result,
    })
    .collect();
    let instructions = [
        (0, 0),
        (1, 1),
        (2, 2),
        (0, 0),
        (1, 4),
        (2, 5),
        (1, 1),
        (2, 7),
    ]
    .into_iter()
    .enumerate()
    .map(|(index, (effect, argument))| Instruction {
        result: ValueId(index + 1),
        operation: Operation::HostCall {
            capability: EFFECTS[effect],
            arguments: vec![ValueId(argument)],
        },
    })
    .collect();
    let effects = [
        ExternalEffect::CaptureRecord {
            record: OUTER,
            field: 0,
            parent_access: RW,
            access: RW,
        },
        ExternalEffect::CaptureRecord {
            record: CHILD,
            field: 0,
            parent_access: RW,
            access: RO,
        },
        ExternalEffect::CallU32Field {
            record: ENTRY,
            field: 0,
            checked_host: SINK,
        },
    ];
    CompilationUnit::validate_with_external_hosts(
        vec![Function {
            parameters: vec![outer],
            result: Type::Unit,
            blocks: vec![Block {
                parameters: vec![(ValueId(0), outer)],
                instructions,
                terminator: Terminator::Return(ValueId(8)),
            }],
        }],
        vec![Export {
            name: "observe".into(),
            function: ROOT,
        }],
        PointerWidth::Bits64,
        vec![
            layout(&[("child", Type::Record(CHILD)), ("ready", Type::Bool)]),
            layout(&[("entry", Type::Record(ENTRY))]),
            layout(&[("raw", U32)]),
        ],
        vec![],
        capabilities,
        ExternalAbi {
            roots: vec![ROOT],
            capabilities: EFFECTS
                .into_iter()
                .zip(effects)
                .map(|(id, effect)| ExternalCapability { id, effect })
                .collect(),
        },
    )
    .unwrap()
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
            roots: &[ROOT],
            effects,
        },
    )
}

#[test]
fn live_nested_capture_requires_exact_authority_and_uses_hygienic_ast() {
    let unit = unit();
    assert_eq!(
        lower_unit(&unit).unwrap_err(),
        LoweringError::UnsupportedSignature
    );
    assert_eq!(
        lower(&unit, &EFFECTS[..2]).unwrap_err(),
        LoweringError::InvalidExternalTargets
    );
    let generated = lower(&unit, &EFFECTS).unwrap();
    assert_eq!(generated.source(), lower(&unit, &EFFECTS).unwrap().source());
    assert_eq!(
        &analyse_module(generated.source()).unwrap(),
        generated.scopes()
    );
}

#[test]
fn live_nested_captures_read_once_keep_old_identity_and_observe_later_replacement() {
    let source = lower(&unit(), &EFFECTS).unwrap();
    let script = r#"
import assert from 'node:assert/strict';
import {mkdtemp, rm, writeFile} from 'node:fs/promises';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
let source = '';
for await (const input of process.stdin) source += input;
const dir = await mkdtemp(join(tmpdir(), 'external-record-capture-'));
try {
    const checked = join(dir, 'checked.mjs');
    const subject = join(dir, 'subject.mjs');
    await writeFile(subject, source);
    await writeFile(checked, `
let callback;
export const install = handler => callback = handler;
export function sink(value) {
    if (!Number.isInteger(value) || value < 0 || value > 0xffffffff) {
        throw new TypeError('expected u32');
    }
    callback(value);
}`);
    const {observe} = await import(pathToFileURL(subject));
    const {install} = await import(pathToFileURL(checked));
    function setup(failAt) {
        const trace = [];
        const failure = {};
        const guard = {entry: {raw: 0}};
        let active = false;
        const original = {
            get entry() {
                trace.push('old.entry');
                return {get raw(){trace.push('old.raw');return 7;}};
            }
        };
        const replacement = Object.create({
            get entry() {
                trace.push('new.entry');
                if (failAt === 'entry') throw failure;
                return {get raw(){trace.push('new.raw');return 9;}};
            }
        });
        let current = original;
        const root = {
            get child() {
                if (!active) return guard;
                trace.push('root.child');
                if (failAt === 'child' && current === replacement) throw failure;
                return current;
            },
            set child(value) {trace.push('root.set');current=value;},
            get ready() {active=true;return true;},
        };
        install(value => {
            trace.push('sink:'+value);
            if (current === original) root.child = replacement;
        });
        return {trace, root, failure, get current(){return current;}, replacement};
    }

    const success = setup();
    assert.equal(observe(success.root), undefined);
    assert.equal(success.current, success.replacement);
    assert.deepEqual(success.trace, [
        'root.child','old.entry','old.raw','sink:7','root.set',
        'root.child','new.entry','new.raw','sink:9',
        'old.entry','old.raw','sink:7',
    ]);
    for (const failureAt of ['child', 'entry']) {
        const failing = setup(failureAt);
        assert.throws(() => observe(failing.root), caught => caught === failing.failure);
        assert.equal(failing.current, failing.replacement);
        const expected = ['root.child','old.entry','old.raw','sink:7','root.set','root.child'];
        if (failureAt === 'entry') expected.push('new.entry');
        assert.deepEqual(failing.trace, expected);
    }
} finally {
    await rm(dir, {recursive:true, force:true});
}
"#;
    let mut child = Command::new("node")
        .args(["--input-type=module", "-e", script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(source.source().as_bytes())
        .unwrap();
    let result = child.wait_with_output().unwrap();
    assert!(
        result.status.success() && result.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
