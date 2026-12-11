//! Lower an independently witnessed external traversal and owned host handoff.
use super::{Effects, RO, U32, edge, host, instruction, word};
use crate::{llbc as l, scalar_core::vectors::bounded_map::live_snapshot::LiveSnapshot};
use core_ir as c;
use std::collections::BTreeMap;

pub(super) struct Layout {
    pub model: c::RecordId,
    pub row: c::RecordId,
    pub saved_row: c::RecordId,
    pub snapshot: c::RecordId,
    pub vector_field: usize,
    pub id_field: usize,
    pub done_field: usize,
    pub title_field: usize,
    pub next_id_field: usize,
}

impl Layout {
    pub(super) fn from_source(
        source: &LiveSnapshot<'_>,
        records: &BTreeMap<l::Id, c::RecordId>,
    ) -> super::Result<Self> {
        let roles = source.roles();
        let get = |nominal| {
            records
                .get(&nominal)
                .copied()
                .ok_or("live snapshot requires its exact model, data row and result layouts")
        };
        Ok(Self {
            model: get(roles.model)?,
            row: get(roles.task)?,
            saved_row: get(roles.saved_task)?,
            snapshot: get(roles.snapshot)?,
            vector_field: roles.input.1,
            id_field: roles.row_fields[0].field,
            done_field: roles.row_fields[1].field,
            title_field: roles.row_fields[2].field,
            next_id_field: roles.next_id.field,
        })
    }
}

pub(super) fn lower(
    layout: Layout,
    key: &str,
    version: u32,
    checked_host: c::HostCapabilityId,
    effects: &mut Effects<'_>,
) -> c::Function {
    let Layout {
        model,
        row,
        saved_row,
        snapshot,
        vector_field,
        id_field,
        done_field,
        title_field,
        next_id_field,
    } = layout;
    let model_ref = c::Type::External(c::ExternalType::Record {
        record: model,
        access: RO,
    });
    let row_ref = c::Type::External(c::ExternalType::Record {
        record: row,
        access: RO,
    });
    let live = c::Type::External(c::ExternalType::Vector {
        element: row,
        access: RO,
    });
    let saved = c::Type::External(c::ExternalType::DetachedVector { element: saved_row });
    let empty = effects.add(
        "empty_snapshot",
        c::ExternalEffect::EmptyDetachedVector { element: saved_row },
        &[],
        saved,
    );
    let capture = effects.add(
        "snapshot_input",
        c::ExternalEffect::CaptureVector {
            record: model,
            field: vector_field,
            access: RO,
        },
        &[model_ref],
        live,
    );
    // The source witness proves a checked u32 cursor widened for the
    // Rust index. Its legacy JS operations use that exact Number.
    let below_length = effects.add(
        "snapshot_loop_test",
        c::ExternalEffect::IndexU32BelowLength { element: row },
        &[live, U32],
        c::Type::Bool,
    );
    let index = effects.add(
        "snapshot_index",
        c::ExternalEffect::IndexU32Record {
            element: row,
            access: RO,
        },
        &[live, U32],
        row_ref,
    );
    let mut read_word = |name, record, field, from| {
        let ty = c::Type::External(c::ExternalType::U32Observation { record, field });
        let call = effects.add(
            name,
            c::ExternalEffect::ReadU32Field {
                record,
                field,
                access: RO,
            },
            &[from],
            ty,
        );
        (call, ty)
    };
    let (id, id_ty) = read_word("snapshot_id", row, id_field, row_ref);
    let (next_id, next_id_ty) = read_word("snapshot_next_id", model, next_id_field, model_ref);
    let mut read_data = |name, field| {
        let ty = c::Type::External(c::ExternalType::DataObservation { record: row, field });
        let call = effects.add(
            name,
            c::ExternalEffect::ReadDataField {
                record: row,
                field,
                access: RO,
            },
            &[row_ref],
            ty,
        );
        (call, ty)
    };
    let (done, done_ty) = read_data("snapshot_done", done_field);
    let (title, title_ty) = read_data("snapshot_title", title_field);
    let append = effects.add(
        "snapshot_append",
        c::ExternalEffect::AppendRecord { element: saved_row },
        &[saved, id_ty, done_ty, title_ty],
        c::Type::Unit,
    );
    let publish = effects.add(
        "snapshot_publish",
        c::ExternalEffect::CallDetachedRecord {
            record: snapshot,
            checked_host,
        },
        &[c::Type::Str, U32, next_id_ty, saved],
        c::Type::Unit,
    );
    c::Function {
        parameters: vec![model_ref],
        result: c::Type::Unit,
        blocks: vec![
            c::Block {
                parameters: vec![(c::ValueId(0), model_ref)],
                instructions: vec![host(1, empty, &[]), word(2, 0)],
                terminator: c::Terminator::Jump(edge(1, &[0, 1, 2])),
            },
            c::Block {
                parameters: vec![
                    (c::ValueId(3), model_ref),
                    (c::ValueId(4), saved),
                    (c::ValueId(5), U32),
                ],
                instructions: vec![host(6, capture, &[3]), host(7, below_length, &[6, 5])],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(7),
                    yes: edge(2, &[3, 4, 5]),
                    no: edge(3, &[3, 4]),
                },
            },
            c::Block {
                parameters: vec![
                    (c::ValueId(8), model_ref),
                    (c::ValueId(9), saved),
                    (c::ValueId(10), U32),
                ],
                instructions: vec![
                    host(11, capture, &[8]),
                    host(12, index, &[11, 10]),
                    host(13, id, &[12]),
                    host(14, done, &[12]),
                    host(15, title, &[12]),
                    host(16, append, &[9, 13, 14, 15]),
                    word(17, 1),
                    instruction(
                        18,
                        c::Operation::Binary {
                            ty: c::UInt::U32,
                            op: c::Arithmetic::Add,
                            overflow: c::Overflow::Checked,
                            left: c::ValueId(10),
                            right: c::ValueId(17),
                        },
                    ),
                ],
                terminator: c::Terminator::Jump(edge(1, &[8, 9, 18])),
            },
            c::Block {
                parameters: vec![(c::ValueId(19), model_ref), (c::ValueId(20), saved)],
                instructions: vec![
                    word(21, version),
                    host(22, next_id, &[19]),
                    instruction(23, c::Operation::Literal(c::Value::Str(key.into()))),
                    host(24, publish, &[23, 21, 22, 20]),
                ],
                terminator: c::Terminator::Return(c::ValueId(24)),
            },
        ],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use backend_js::{CheckedExternalTargets, CheckedOwnedRecordImport};
    use std::{
        io::Write,
        process::{Command, Stdio},
    };

    const APP: c::RecordId = c::RecordId(0);
    const MODEL: c::RecordId = c::RecordId(1);
    const ROW: c::RecordId = c::RecordId(2);
    const SAVED_ROW: c::RecordId = c::RecordId(3);
    const SNAPSHOT: c::RecordId = c::RecordId(4);
    const ROOT: c::FunctionId = c::FunctionId(0);
    const SAVE: c::FunctionId = c::FunctionId(1);
    const HOST: c::HostCapabilityId = c::HostCapabilityId(0);

    fn schema(fields: &[(&str, c::Type)]) -> c::RecordLayout {
        c::RecordLayout {
            fields: fields
                .iter()
                .map(|&(name, ty)| c::RecordField {
                    name: name.into(),
                    ty,
                })
                .collect(),
        }
    }

    fn fixture_layout() -> Layout {
        Layout {
            model: MODEL,
            row: ROW,
            saved_row: SAVED_ROW,
            snapshot: SNAPSHOT,
            vector_field: 0,
            id_field: 0,
            done_field: 1,
            title_field: 2,
            next_id_field: 1,
        }
    }

    fn emitted(profile: c::PointerWidth, layout: Layout, version: u32) -> String {
        let mut capabilities = vec![c::HostCapability {
            name: "write".into(),
            parameters: vec![c::Type::Str, c::Type::Record(SNAPSHOT)],
            result: c::Type::Unit,
        }];
        let mut abi = c::ExternalAbi {
            roots: vec![ROOT],
            capabilities: vec![],
        };
        let save = lower(
            layout,
            "fixture",
            version,
            HOST,
            &mut Effects {
                function: SAVE,
                capabilities: &mut capabilities,
                abi: &mut abi,
            },
        );
        let input = c::Type::External(c::ExternalType::Record {
            record: APP,
            access: super::super::RW,
        });
        let capture = Effects {
            function: ROOT,
            capabilities: &mut capabilities,
            abi: &mut abi,
        }
        .add(
            "capture",
            c::ExternalEffect::CaptureRecord {
                record: APP,
                field: 0,
                parent_access: super::super::RW,
                access: RO,
            },
            &[input],
            save.parameters[0],
        );
        let driver = c::Function {
            parameters: vec![input],
            result: c::Type::Unit,
            blocks: vec![c::Block {
                parameters: vec![(c::ValueId(0), input)],
                instructions: vec![
                    host(1, capture, &[0]),
                    instruction(
                        2,
                        c::Operation::Call {
                            function: SAVE,
                            arguments: vec![c::ValueId(1)],
                        },
                    ),
                ],
                terminator: c::Terminator::Return(c::ValueId(2)),
            }],
        };
        let effects: Vec<_> = abi.capabilities.iter().map(|entry| entry.id).collect();
        let vector = |element| c::Type::Vector(c::VectorElement::Record(element));
        let unit = c::CompilationUnit::validate_with_external_hosts(
            vec![driver, save],
            vec![c::Export {
                name: "test_save".into(),
                function: ROOT,
            }],
            profile,
            vec![
                schema(&[("model", c::Type::Record(MODEL))]),
                schema(&[("tasks", vector(ROW)), ("next_id", U32)]),
                schema(&[
                    ("id", U32),
                    ("done", c::Type::Bool),
                    ("title", c::Type::String),
                ]),
                schema(&[
                    ("id", U32),
                    ("completed", c::Type::Bool),
                    ("title", c::Type::String),
                ]),
                schema(&[
                    ("version", U32),
                    ("next_id", U32),
                    ("rows", vector(SAVED_ROW)),
                ]),
            ],
            vec![],
            capabilities,
            abi,
        )
        .unwrap();
        backend_js::lower_unit_with_external_targets(
            &unit, &[],
            &[CheckedOwnedRecordImport {
                capability: HOST,
                specifier: "data:text/javascript,export function save(key,data){globalThis.checked(key,data)}",
                exported_name: "save",
            }],
            None,
            CheckedExternalTargets { roots: &[ROOT], effects: &effects },
        ).unwrap().source().to_owned()
    }

    #[test]
    #[ignore = "requires the pinned existing full TodoMVC Charon artifact"]
    fn unchanged_snapshot_roles_bind_into_core() {
        use crate::scalar_core::vectors::bounded_map::live_snapshot::certify;
        let file = std::env::var_os("LLBC_LIVE_SNAPSHOT_ACTUAL").unwrap();
        let source: l::Source = serde_json::from_slice(&std::fs::read(file).unwrap()).unwrap();
        let mut candidates = source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .filter(|decl| {
                decl.item_meta.name.last().and_then(l::PathPart::ident) == Some("snapshot")
            })
            .filter_map(|decl| certify(&source, decl).ok());
        let original = candidates.next().expect("checked unchanged snapshot");
        assert!(candidates.next().is_none());
        let roles = original.roles();
        let records = BTreeMap::from([
            (roles.model, MODEL),
            (roles.task, ROW),
            (roles.saved_task, SAVED_ROW),
            (roles.snapshot, SNAPSHOT),
        ]);
        let layout = Layout::from_source(&original, &records).unwrap();
        assert!(Layout::from_source(&original, &BTreeMap::new()).is_err());
        assert_eq!(
            emitted(roles.pointer_width, layout, roles.version_value),
            emitted(roles.pointer_width, fixture_layout(), 1),
        );
    }

    #[test]
    fn snapshot_recaptures_live_index_and_hands_off_after_loop() {
        let node = r#"
            import assert from 'node:assert/strict';
            let source = '';
            for await (const chunk of process.stdin) source += chunk;
            const {test_save: save} = await import('data:text/javascript,' + encodeURIComponent(source));
            let seen;
            const log = [];
            const note = label => {log[log.length] = label;};
            const originalError = new Error('row getter failure');
            const pushError = new Error('push failure');
            globalThis.checked = (key, data) => {
                note('host');
                assert.equal(key, 'fixture');
                seen = data;
            };
            function input(mode) {
                let captures = 0;
                let nextIds = 0;
                const row = {
                    get id() {note('id'); return 0xffffffff;},
                    get done() {note('done'); return true;},
                    get title() {
                        note('title');
                        if (mode === 'throw') throw originalError;
                        return 'current row';
                    },
                };
                return {model: {
                    get tasks() {
                        ++captures;
                        if (captures === 1) return [];
                        note('capture' + captures);
                        if (captures === 3) {
                            return {
                                get length() {note('bounds'); return mode === 'short' ? 0 : 1;},
                                get 0() {note('index'); return row;},
                            };
                        }
                        return {get length() {note('header'); return '0.5';}};
                    },
                    get next_id() {
                        if (++nextIds <= 3) return 1;
                        note('next');
                        return 0xffffffff;
                    },
                }};
            }
            save(input());
            assert.deepEqual(seen, {
                version: 1, next_id: 0xffffffff,
                rows: [{id: 0xffffffff, completed: true, title: 'current row'}],
            });
            const full = ['capture2','header','capture3','bounds','index','id','done','title',
                          'capture4','header','next','host'];
            assert.deepEqual(log.splice(0), full);
            assert.throws(() => save(input('short')), {message:'Rust panic'});
            assert.deepEqual(log.splice(0), full.slice(0, 4));
            assert.throws(() => save(input('throw')), error => error === originalError);
            assert.deepEqual(log.splice(0), full.slice(0, 8));
            const originalPush = Array.prototype.push;
            let failure;
            try {
                Array.prototype.push = () => {throw pushError;};
                save(input());
            } catch (error) {
                failure = error;
            } finally {
                Array.prototype.push = originalPush;
            }
            assert.equal(failure, pushError);
            assert.deepEqual(log, full.slice(0, 8));
        "#;
        for profile in [c::PointerWidth::Bits32, c::PointerWidth::Bits64] {
            let mut child = Command::new("node")
                .args(["--input-type=module", "--eval", node])
                .stdin(Stdio::piped())
                .spawn()
                .unwrap();
            child
                .stdin
                .take()
                .unwrap()
                .write_all(emitted(profile, fixture_layout(), 1).as_bytes())
                .unwrap();
            assert!(child.wait().unwrap().success());
        }
    }
}
