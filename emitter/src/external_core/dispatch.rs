//! Ordered checked dispatch shared by the source frontends.
use super::RW;
use core_ir as c;

const WORD: c::Type = c::Type::UInt(c::UInt::U32);

pub(crate) fn lower_dispatch(
    input: c::RecordId,
    event: c::RecordId,
    matches: &[(u32, c::FunctionId)],
) -> c::Function {
    let arms = matches.len();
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
    for (index, &(tag, callee)) in matches.iter().enumerate() {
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
    c::Function {
        parameters: vec![record, WORD, WORD],
        result: c::Type::Unit,
        blocks: tests,
    }
}
