//! Lower a checked external dispatch only when all original arms have callees.
use super::{RW, Result};
use crate::scalar_core::dispatch_prefix::Prefix;
use core_ir as c;
use std::collections::BTreeMap;

const WORD: c::Type = c::Type::UInt(c::UInt::U32);

pub(super) fn lower(
    prefix: &Prefix,
    input: c::RecordId,
    event: c::RecordId,
    callees: &BTreeMap<u32, c::FunctionId>,
) -> Result<c::Function> {
    let arms = prefix.arms.len();
    if arms == 0 || callees.len() != arms || prefix.event_field != 0 {
        return Err("external dispatch requires all checked arms and the exact Event field".into());
    }
    let matches = prefix
        .arms
        .iter()
        .map(|arm| {
            callees
                .get(&arm.tag)
                .copied()
                .map(|id| (arm.tag, id))
                .ok_or("missing checked dispatch arm")
        })
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let record = c::Type::External(c::ExternalType::Record {
        record: input,
        access: RW,
    });
    let event_type = c::Type::Record(event);
    let fallback = 2 * arms;
    let mut next = 0;
    let mut fresh = || {
        let id = c::ValueId(next);
        next += 1;
        id
    };
    let mut tests = Vec::with_capacity(arms);
    let mut bodies = Vec::with_capacity(arms);
    for (index, (tag, callee)) in matches.into_iter().enumerate() {
        let app = fresh();
        let code = fresh();
        let third = fresh();
        let event_parameter;
        let mut instructions = vec![];
        let event = if index == 0 {
            let result = fresh();
            instructions.push(c::Instruction {
                result,
                operation: c::Operation::Record {
                    record: event,
                    fields: vec![third],
                },
            });
            event_parameter = (third, WORD);
            result
        } else {
            event_parameter = (third, event_type);
            third
        };
        let expected = fresh();
        instructions.push(c::Instruction {
            result: expected,
            operation: c::Operation::Literal(c::Value::UInt {
                ty: c::UInt::U32,
                value: tag.into(),
            }),
        });
        let condition = fresh();
        instructions.push(c::Instruction {
            result: condition,
            operation: c::Operation::Compare {
                ty: WORD,
                op: c::Comparison::Equal,
                left: code,
                right: expected,
            },
        });
        let no = if index + 1 == arms {
            c::Edge {
                target: c::BlockId(fallback),
                arguments: vec![],
            }
        } else {
            c::Edge {
                target: c::BlockId(index + 1),
                arguments: vec![app, code, event],
            }
        };
        tests.push(c::Block {
            parameters: vec![(app, record), (code, WORD), event_parameter],
            instructions,
            terminator: c::Terminator::Branch {
                condition,
                yes: c::Edge {
                    target: c::BlockId(arms + index),
                    arguments: vec![app, event],
                },
                no,
            },
        });
        let app = fresh();
        let event = fresh();
        let result = fresh();
        bodies.push(c::Block {
            parameters: vec![(app, record), (event, event_type)],
            instructions: vec![c::Instruction {
                result,
                operation: c::Operation::Call {
                    function: callee,
                    arguments: vec![app, event],
                },
            }],
            terminator: c::Terminator::Return(result),
        });
    }
    tests.extend(bodies);
    let nothing = fresh();
    tests.push(c::Block {
        parameters: vec![],
        instructions: vec![c::Instruction {
            result: nothing,
            operation: c::Operation::Literal(c::Value::Unit),
        }],
        terminator: c::Terminator::Return(nothing),
    });
    Ok(c::Function {
        parameters: vec![record, WORD, WORD],
        result: c::Type::Unit,
        blocks: tests,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{llbc as l, scalar_core::dispatch_prefix};
    use std::fs;

    #[derive(Default)]
    struct Calls(Vec<(u64, u64)>);

    impl c::Host for Calls {
        fn call(
            &mut self,
            _: &c::HostCapability,
            arguments: &[c::Value],
        ) -> std::result::Result<c::Value, c::HostFailure> {
            let [
                c::Value::UInt { value: tag, .. },
                c::Value::UInt { value: handle, .. },
            ] = arguments
            else {
                panic!("checked tag and handle");
            };
            self.0.push((*tag, *handle));
            Ok(c::Value::Unit)
        }
    }

    #[test]
    #[ignore = "requires the pinned unchanged TodoMVC workspace LLBC"]
    fn unchanged_dispatch_selects_exactly_one_private_arm_or_returns() {
        let path = std::env::var_os("LLBC_DISPATCH_PREFIX_ACTUAL").unwrap();
        let source: l::Source = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
        let declaration = source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|declaration| {
                declaration
                    .item_meta
                    .name
                    .last()
                    .and_then(l::PathPart::ident)
                    == Some("on_event")
            })
            .unwrap();
        let prefix = dispatch_prefix::check(&source, declaration).unwrap();
        let app_id = c::RecordId(0);
        let event_id = c::RecordId(1);
        let app = c::Type::External(c::ExternalType::Record {
            record: app_id,
            access: RW,
        });
        let event = c::Type::Record(event_id);
        let root = c::FunctionId(0);
        let cap = c::HostCapabilityId(0);
        let mut callees = BTreeMap::new();
        let mut functions = vec![];
        let word = |value| c::Value::UInt {
            ty: c::UInt::U32,
            value,
        };
        for arm in &prefix.arms {
            callees.insert(arm.tag, c::FunctionId(functions.len() + 1));
            // Stand-in for an independently checked effectful arm. This test
            // exercises only the original dispatch, not the app's arm bodies.
            functions.push(c::Function {
                parameters: vec![app, event],
                result: c::Type::Unit,
                blocks: vec![c::Block {
                    parameters: vec![(c::ValueId(0), app), (c::ValueId(1), event)],
                    instructions: vec![
                        c::Instruction {
                            result: c::ValueId(2),
                            operation: c::Operation::Literal(word(arm.tag.into())),
                        },
                        c::Instruction {
                            result: c::ValueId(3),
                            operation: c::Operation::RecordField {
                                record: c::ValueId(1),
                                field: 0,
                            },
                        },
                        c::Instruction {
                            result: c::ValueId(4),
                            operation: c::Operation::HostCall {
                                capability: cap,
                                arguments: vec![c::ValueId(2), c::ValueId(3)],
                            },
                        },
                    ],
                    terminator: c::Terminator::Return(c::ValueId(4)),
                }],
            });
        }
        functions.insert(0, lower(&prefix, app_id, event_id, &callees).unwrap());
        callees.pop_first();
        assert!(lower(&prefix, app_id, event_id, &callees).is_err());
        let unit = c::CompilationUnit::validate_with_external_hosts(
            functions,
            vec![c::Export {
                name: "test_dispatch".into(),
                function: root,
            }],
            source.translated.pointer_width().unwrap(),
            vec![
                c::RecordLayout { fields: vec![] },
                c::RecordLayout {
                    fields: vec![c::RecordField {
                        name: "raw".into(),
                        ty: WORD,
                    }],
                },
            ],
            vec![],
            vec![c::HostCapability {
                name: "test_arm".into(),
                parameters: vec![WORD, WORD],
                result: c::Type::Unit,
            }],
            c::ExternalAbi {
                roots: vec![root],
                capabilities: vec![],
            },
        )
        .unwrap();
        let c::Type::External(kind) = app else {
            unreachable!()
        };
        let handle = c::Value::External(c::ExternalHandle::new(kind, 81));
        let mut calls = Calls::default();
        let mut storage = unit.record_storage();
        for arm in &prefix.arms {
            assert_eq!(
                unit.execute_with_host(
                    root,
                    &[handle.clone(), word(arm.tag.into()), word(u32::MAX.into())],
                    500,
                    &mut storage,
                    &mut calls,
                ),
                Ok(c::Value::Unit)
            );
        }
        assert_eq!(
            unit.execute_with_host(
                root,
                &[handle, word(u32::MAX.into()), word(0)],
                500,
                &mut storage,
                &mut calls,
            ),
            Ok(c::Value::Unit)
        );
        assert_eq!(
            calls.0,
            prefix
                .arms
                .iter()
                .map(|arm| (u64::from(arm.tag), u64::from(u32::MAX)))
                .collect::<Vec<_>>(),
        );
    }
}
