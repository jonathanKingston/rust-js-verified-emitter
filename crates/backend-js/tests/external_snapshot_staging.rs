use backend_js::{
    CheckedExternalTargets, CheckedOwnedRecordImport, lower_unit_with_external_targets,
};
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};

const INPUT: RecordId = RecordId(0);
const ROW: RecordId = RecordId(1);
const SNAPSHOT: RecordId = RecordId(2);
const CONSUMER: HostCapabilityId = HostCapabilityId(0);
const ROOT: FunctionId = FunctionId(0);
const WORD: Type = Type::UInt(UInt::U32);
const LIVE: Type = Type::External(ExternalType::Record {
    record: INPUT,
    access: RecordAccess::ReadWrite,
});
const BUFFER: Type = Type::External(ExternalType::DetachedVector { element: ROW });
const BOOL_OBSERVATION: Type = Type::External(ExternalType::DataObservation {
    record: INPUT,
    field: 1,
});
const TITLE_OBSERVATION: Type = Type::External(ExternalType::DataObservation {
    record: INPUT,
    field: 2,
});
const ID_OBSERVATION: Type = Type::External(ExternalType::U32Observation {
    record: INPUT,
    field: 0,
});
const EFFECTS: [HostCapabilityId; 6] = [
    HostCapabilityId(1),
    HostCapabilityId(2),
    HostCapabilityId(3),
    HostCapabilityId(4),
    HostCapabilityId(5),
    HostCapabilityId(6),
];

fn call(result: usize, effect: usize, args: &[usize]) -> Instruction {
    Instruction {
        result: ValueId(result),
        operation: Operation::HostCall {
            capability: EFFECTS[effect],
            arguments: args.iter().copied().map(ValueId).collect(),
        },
    }
}

fn field(name: &str, ty: Type) -> RecordField {
    RecordField {
        name: name.into(),
        ty,
    }
}

fn unit(
    profile: PointerWidth,
    append_bool: Type,
    consumer_record: RecordId,
) -> Result<CompilationUnit, UnitError> {
    let row = Type::Vector(VectorElement::Record(ROW));
    let layouts = vec![
        RecordLayout {
            fields: vec![
                field("id", WORD),
                field("done", Type::Bool),
                field("title", Type::String),
            ],
        },
        RecordLayout {
            fields: vec![
                field("id", WORD),
                field("completed", Type::Bool),
                field("title", Type::String),
            ],
        },
        RecordLayout {
            fields: vec![field("rows", row)],
        },
    ];
    let rw = RecordAccess::ReadWrite;
    let contracts = [
        (
            "empty",
            vec![],
            BUFFER,
            ExternalEffect::EmptyDetachedVector { element: ROW },
        ),
        (
            "id",
            vec![LIVE],
            ID_OBSERVATION,
            ExternalEffect::ReadU32Field {
                record: INPUT,
                field: 0,
                access: rw,
            },
        ),
        (
            "done",
            vec![LIVE],
            BOOL_OBSERVATION,
            ExternalEffect::ReadDataField {
                record: INPUT,
                field: 1,
                access: rw,
            },
        ),
        (
            "title",
            vec![LIVE],
            TITLE_OBSERVATION,
            ExternalEffect::ReadDataField {
                record: INPUT,
                field: 2,
                access: rw,
            },
        ),
        (
            "push",
            vec![BUFFER, ID_OBSERVATION, append_bool, TITLE_OBSERVATION],
            Type::Unit,
            ExternalEffect::AppendRecord { element: ROW },
        ),
        (
            "save",
            vec![Type::Str, BUFFER],
            Type::Unit,
            ExternalEffect::CallDetachedRecord {
                record: SNAPSHOT,
                checked_host: CONSUMER,
            },
        ),
    ];
    let mut capabilities = vec![HostCapability {
        name: "checked_save".into(),
        parameters: vec![Type::Str, Type::Record(consumer_record)],
        result: Type::Unit,
    }];
    capabilities.extend(
        contracts
            .iter()
            .map(|(name, parameters, result, _)| HostCapability {
                name: (*name).into(),
                parameters: parameters.clone(),
                result: *result,
            }),
    );
    let root = Function {
        parameters: vec![LIVE],
        result: Type::Unit,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), LIVE)],
            instructions: vec![
                call(1, 0, &[]),
                call(2, 1, &[0]),
                call(3, 2, &[0]),
                call(4, 3, &[0]),
                call(5, 4, &[1, 2, 3, 4]),
                Instruction {
                    result: ValueId(6),
                    operation: Operation::Literal(Value::Str("key".into())),
                },
                call(7, 5, &[6, 1]),
            ],
            terminator: Terminator::Return(ValueId(7)),
        }],
    };
    CompilationUnit::validate_with_external_hosts(
        vec![root],
        vec![Export {
            name: "save".into(),
            function: ROOT,
        }],
        profile,
        layouts,
        vec![],
        capabilities,
        ExternalAbi {
            roots: vec![ROOT],
            capabilities: EFFECTS
                .into_iter()
                .zip(contracts)
                .map(|(id, (_, _, _, effect))| ExternalCapability { id, effect })
                .collect(),
        },
    )
}

#[test]
fn checked_consumer_observes_detached_late_values_in_original_order() {
    let target = || CheckedExternalTargets {
        roots: &[ROOT],
        effects: &EFFECTS,
    };
    let host = CheckedOwnedRecordImport {
        capability: CONSUMER,
        specifier: "data:text/javascript,export function sink(key, value) {globalThis.sink(key, value)}",
        exported_name: "sink",
    };
    let node = r#"
        import assert from 'node:assert/strict';
        let source = '';
        for await (const chunk of process.stdin) source += chunk;
        const {save} = await import('data:text/javascript,' + encodeURIComponent(source));
        const trace = [];
        const seen = [];
        const hostFailure = new TypeError('checked host rejected late row');
        globalThis.sink = (key, data) => {
            trace.push('host');
            assert.equal(key, 'key');
            const [{id, completed, title}] = data.rows;
            if (!Number.isInteger(id) || typeof completed !== 'boolean' || typeof title !== 'string') {
                throw hostFailure;
            }
            seen.push(data);
        };
        function row(late) {
            const reads = {};
            const record = {};
            for (const [key, before] of [['id', 1], ['done', false], ['title', 'validated']]) {
                Object.defineProperty(record, key, {
                    enumerable: true,
                    get() {
                        trace.push(key);
                        reads[key] = (reads[key] || 0) + 1;
                        const guardReads = key === 'id' ? 3 : 1;
                        if (reads[key] <= guardReads) return before;
                        assert.equal(reads[key], guardReads + 1);
                        if (late[key] instanceof Error) throw late[key];
                        return late[key];
                    },
                });
            }
            return record;
        }
        const first = row({id: 0xffffffff, done: true, title: 'observed'});
        save(first);
        save(row({id: 2, done: false, title: 'second'}));
        assert.deepEqual(seen[0], {rows: [{id: 0xffffffff, completed: true, title: 'observed'}]});
        assert.deepEqual(Object.keys(seen[0].rows[0]), ['id', 'completed', 'title']);
        assert.notEqual(seen[0].rows, seen[1].rows);
        assert.notEqual(seen[0].rows[0], first);
        const reads = ['id', 'id', 'id', 'done', 'title', 'id', 'done', 'title', 'host'];
        assert.deepEqual(trace.splice(0), [...reads, ...reads]);

        for (const invalid of [
            {id: '1', done: false, title: 'text'},
            {id: 1, done: 0, title: 'text'},
            {id: 1, done: false, title: {String: 'text'}},
        ]) {
            assert.throws(() => save(row(invalid)), error => error === hostFailure);
            assert.deepEqual(trace.splice(0), reads);
        }
        const getterError = new Error('original getter exception');
        assert.throws(() => save(row({id: 7, done: getterError})), error => error === getterError);
        assert.deepEqual(trace, reads.slice(0, 7));
        assert.equal(seen.length, 2);
    "#;
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = unit(profile, BOOL_OBSERVATION, SNAPSHOT).unwrap();
        assert!(lower_unit_with_external_targets(&unit, &[], &[], None, target()).is_err());
        let generated = lower_unit_with_external_targets(
            &unit,
            &[],
            std::slice::from_ref(&host),
            None,
            target(),
        )
        .unwrap();
        let mut child = Command::new("node")
            .args(["--input-type=module", "--eval", node])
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
}

#[test]
fn refuses_retyping_and_wrong_checked_nominal() {
    assert!(unit(PointerWidth::Bits64, TITLE_OBSERVATION, SNAPSHOT).is_err());
    assert!(unit(PointerWidth::Bits64, BOOL_OBSERVATION, ROW).is_err());
}
