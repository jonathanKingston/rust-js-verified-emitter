//! Entry conditions for closed private vector traversals.
use super::{Result, c};

pub(super) fn check(
    functions: &[c::Function],
    roots: usize,
    capabilities: &[c::HostCapability],
) -> Result<()> {
    let scalar = |ty| {
        matches!(
            ty,
            c::Type::UInt(_)
                | c::Type::Bool
                | c::Type::Unit
                | c::Type::Str
                | c::Type::String
                | c::Type::ByteSlice
                | c::Type::OptionalU32
                | c::Type::Enum(_)
        )
    };
    let root_inputs = functions
        .get(..roots)
        .ok_or("private vector domain has incomplete selected roots")?;
    if root_inputs
        .iter()
        .flat_map(|function| &function.parameters)
        .any(|&ty| !scalar(ty))
    {
        return Err("private vector traversal requires closed owned inputs".into());
    }
    if functions
        .iter()
        .any(|function| matches!(function.result, c::Type::RecordRef { .. }))
    {
        return Err("private vector traversal refuses returned storage references".into());
    }
    if capabilities.iter().any(|host| {
        !scalar(host.result)
            && !matches!(
                host.result,
                c::Type::WireRecord(_) | c::Type::OptionalWireRecord(_) | c::Type::WireVector(_)
            )
    }) {
        return Err("private vector traversal refuses owned host results".into());
    }
    if functions
        .iter()
        .flat_map(|function| &function.blocks)
        .any(|block| {
            block.instructions.iter().any(|instruction| {
            matches!(&instruction.operation, c::Operation::Literal(value) if !scalar(value.ty()))
        })
        })
    {
        return Err("private vector traversal refuses opaque owned literals".into());
    }
    // The remaining vector constructors are VectorEmpty and capped
    // VectorAppend. Lazy wire views and typed value transfers use distinct
    // carriers, and the ordinary Core validator checks every use.
    Ok(())
}

use super::{RecordContext, l, vectors::private_observation};
use std::collections::BTreeSet;

/// Candidate admission is discharged by the closed-source storage planner
/// and the validated Core unit. The exact consumer must be visited normally.
pub(super) fn discover<'source>(
    source: &'source l::Source,
    declaration: &'source l::Declaration,
    body: &l::StructuredBody,
    records: &RecordContext<'source>,
) -> Result<Option<private_observation::Witness<'source>>> {
    let mut candidates = BTreeSet::new();
    for (traversal, statement) in body.body.statements.iter().enumerate() {
        let l::StatementKind::Loop(loop_) = &statement.kind else {
            continue;
        };
        for pair in loop_.statements.windows(2) {
            let [
                l::Statement {
                    kind: l::StatementKind::Assign(_, l::Rvalue::Ref(borrow)),
                },
                l::Statement {
                    kind: l::StatementKind::Call(call),
                },
            ] = pair
            else {
                continue;
            };
            let l::PlaceKind::Projection(base, l::Projection::Field(None, field)) =
                &borrow.place.kind
            else {
                continue;
            };
            let l::PlaceKind::Local(owner) = base.kind else {
                continue;
            };
            if owner > body.locals.arg_count
                && matches!(records.vectors.validate_len_call(call), Ok(true))
            {
                candidates.insert((traversal, owner, *field));
            }
        }
    }
    let mut witnessed = None;
    for (traversal, owner, field) in candidates {
        let field = private_observation::OwnedField {
            traversal,
            owner,
            field,
        };
        let Ok(witness) =
            private_observation::Witness::certify(source, declaration, records, field, |used| {
                readonly_target(source, used)
            })
        else {
            continue;
        };
        if witnessed.replace(witness).is_some() {
            return Err(
                "private storage currently checks one owned vector traversal per function".into(),
            );
        }
    }
    Ok(witnessed)
}

fn readonly_target(source: &l::Source, used: private_observation::ReadonlyUse) -> bool {
    let Some(callee) = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|declaration| declaration.def_id == used.callee)
    else {
        return false;
    };
    let Ok(signature) = serde_json::from_value::<l::Signature>(callee.signature.clone()) else {
        return false;
    };
    callee.item_meta.is_local
        && !callee.item_meta.is_extern
        && callee.src == "Normal"
        && signature.abi == "Rust"
        && signature.is_unsafe == false
        && !signature.is_variadic
        && !matches!(signature.output.get(), l::Type::Ref(..))
        && signature
            .inputs
            .iter()
            .all(|ty| !matches!(ty.get(), l::Type::Ref(_, _, l::Mutability::Mut)))
        && signature.inputs.get(used.argument).is_some_and(|ty| {
            matches!(ty.get(), l::Type::Ref(_, inner, l::Mutability::Shared)
                if matches!(inner.get(), l::Type::Adt(adt) if adt.id == used.element))
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn function(parameters: Vec<c::Type>) -> c::Function {
        c::Function {
            parameters,
            result: c::Type::Unit,
            blocks: vec![c::Block {
                parameters: vec![],
                instructions: vec![],
                terminator: c::Terminator::Return(c::ValueId(0)),
            }],
        }
    }

    #[test]
    fn only_closed_entries_can_establish_the_owned_vector_premise() {
        let rows = c::VectorElement::Record(c::RecordId(0));
        let vector = c::Type::Vector(rows);
        let source = c::HostCapability {
            name: "source".into(),
            parameters: vec![],
            result: c::Type::WireVector(c::RecordId(0)),
        };
        assert!(
            check(
                &[function(vec![c::Type::Bool]), function(vec![vector])],
                1,
                &[source]
            )
            .is_ok()
        );
        assert_eq!(
            check(&[function(vec![vector])], 1, &[]).unwrap_err(),
            "private vector traversal requires closed owned inputs"
        );
        assert_eq!(
            check(
                &[function(vec![])],
                1,
                &[c::HostCapability {
                    name: "source".into(),
                    parameters: vec![],
                    result: vector,
                }]
            )
            .unwrap_err(),
            "private vector traversal refuses owned host results"
        );
        let mut literal = function(vec![]);
        literal.blocks[0].instructions.push(c::Instruction {
            result: c::ValueId(0),
            operation: c::Operation::Literal(c::Value::vector(rows, vec![])),
        });
        assert_eq!(
            check(&[literal], 1, &[]).unwrap_err(),
            "private vector traversal refuses opaque owned literals"
        );
    }
}
