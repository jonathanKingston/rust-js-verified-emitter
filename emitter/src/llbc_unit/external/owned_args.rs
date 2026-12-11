//! Borrow ordinary Core-owned fields for an independently checked readonly callee.
use super::Result;
use crate::scalar_core::CallSignature;
use core_ir as c;

pub(super) fn lower(checked: &CallSignature, inputs: &[c::Type]) -> Result<c::Function> {
    if inputs.len() != checked.parameters.len()
        || inputs
            .iter()
            .any(|input| matches!(input, c::Type::External(_)))
        || matches!(
            checked.result,
            c::Type::RecordRef { .. } | c::Type::External(_)
        )
    {
        return Err("owned argument adapter requires a closed Core callee signature".into());
    }
    let parameters = inputs
        .iter()
        .enumerate()
        .map(|(index, &ty)| (c::ValueId(index), ty))
        .collect::<Vec<_>>();
    let mut instructions = vec![];
    let mut next = inputs.len();
    let mut push = |operation| {
        let result = c::ValueId(next);
        next += 1;
        instructions.push(c::Instruction { result, operation });
        result
    };
    let arguments = parameters
        .iter()
        .zip(&checked.parameters)
        .map(|(&(value, input), &parameter)| match (input, parameter) {
            (input, parameter) if input == parameter => Ok(value),
            (
                c::Type::Record(value_record),
                c::Type::RecordRef {
                    record,
                    access: c::RecordAccess::ReadOnly,
                },
            ) if value_record == record => Ok(push(c::Operation::RecordAllocate {
                value,
                access: c::RecordAccess::ReadOnly,
            })),
            _ => Err("owned argument adapter requires an exact readonly layout"),
        })
        .collect::<std::result::Result<_, _>>()?;
    let result = push(c::Operation::Call {
        function: checked.function,
        arguments,
    });
    Ok(c::Function {
        parameters: inputs.to_vec(),
        result: checked.result,
        blocks: vec![c::Block {
            parameters,
            instructions,
            terminator: c::Terminator::Return(result),
        }],
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use backend_js::lower_unit;

    #[test]
    fn readonly_bridge_preserves_layout_and_refuses_upgrades_or_escape() {
        let record = c::RecordId(0);
        let input = c::Type::Record(record);
        let readonly = c::Type::RecordRef {
            record,
            access: c::RecordAccess::ReadOnly,
        };
        let result = c::Type::UInt(c::UInt::U32);
        let mut signature = CallSignature {
            function: c::FunctionId(2),
            parameters: vec![readonly],
            result,
        };
        let adapter = lower(&signature, &[input]).unwrap();
        let target = c::Function {
            parameters: vec![readonly],
            result,
            blocks: vec![c::Block {
                parameters: vec![(c::ValueId(0), readonly)],
                instructions: vec![c::Instruction {
                    result: c::ValueId(1),
                    operation: c::Operation::RecordRead {
                        record: c::ValueId(0),
                        field: 0,
                    },
                }],
                terminator: c::Terminator::Return(c::ValueId(1)),
            }],
        };
        let entry = c::Function {
            parameters: vec![result],
            result,
            blocks: vec![c::Block {
                parameters: vec![(c::ValueId(0), result)],
                instructions: vec![
                    c::Instruction {
                        result: c::ValueId(1),
                        operation: c::Operation::Record {
                            record,
                            fields: vec![c::ValueId(0)],
                        },
                    },
                    c::Instruction {
                        result: c::ValueId(2),
                        operation: c::Operation::Call {
                            function: c::FunctionId(1),
                            arguments: vec![c::ValueId(1)],
                        },
                    },
                ],
                terminator: c::Terminator::Return(c::ValueId(2)),
            }],
        };
        let unit = c::CompilationUnit::validate_with_records(
            vec![entry, adapter, target],
            vec![c::Export {
                name: "read".into(),
                function: c::FunctionId(0),
            }],
            c::Boundary::CheckedRustScalars,
            c::PointerWidth::Bits64,
            vec![c::RecordLayout {
                fields: vec![c::RecordField {
                    name: "raw".into(),
                    ty: result,
                }],
            }],
        )
        .unwrap();
        lower_unit(&unit).unwrap();
        assert!(lower(&signature, &[c::Type::Record(c::RecordId(1))]).is_err());
        signature.parameters[0] = c::Type::RecordRef {
            record,
            access: c::RecordAccess::ReadWrite,
        };
        assert!(lower(&signature, &[input]).is_err());
        signature.result = readonly;
        assert!(lower(&signature, &[signature.parameters[0]]).is_err());
    }
}
