//! Entry conditions for closed private vector traversals.
use super::{Result, c};

pub(super) fn check(
    functions: &[c::Function],
    roots: usize,
    capabilities: &[c::HostCapability],
    witnesses: &BTreeSet<usize>,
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
                | c::Type::Option(c::OptionPayload::UInt(c::UInt::U32))
                | c::Type::Enum(_)
        )
    };
    let root_inputs = functions
        .get(..roots)
        .ok_or("private vector domain has incomplete selected roots")?;
    let mut closed = BTreeSet::new();
    for (root, function) in root_inputs.iter().enumerate() {
        let reachable = reachable(functions, root)?;
        if reachable.is_disjoint(witnesses) {
            continue;
        }
        if function.parameters.iter().any(|&ty| !scalar(ty)) {
            return Err("private vector traversal requires closed owned inputs".into());
        }
        closed.extend(reachable);
    }
    for member in closed {
        let function = &functions[member];
        if matches!(function.result, c::Type::RecordRef { .. }) {
            return Err("private vector traversal refuses returned storage references".into());
        }
        for operation in operations(function) {
            match operation {
                c::Operation::HostCall { capability, .. } => {
                    let result = capabilities
                        .get(capability.0)
                        .ok_or("private vector traversal has an unresolved host result")?
                        .result;
                    if !scalar(result)
                        && !matches!(
                            result,
                            c::Type::WireRecord(_)
                                | c::Type::OptionalWireRecord(_)
                                | c::Type::WireVector(_)
                        )
                    {
                        return Err("private vector traversal refuses owned host results".into());
                    }
                }
                c::Operation::Literal(value) if !scalar(value.ty()) => {
                    return Err("private vector traversal refuses opaque owned literals".into());
                }
                _ => {}
            }
        }
    }
    // The remaining vector constructors are VectorEmpty and capped
    // VectorAppend. Lazy wire views and typed value transfers use distinct
    // carriers, and the ordinary Core validator checks every use.
    Ok(())
}

fn operations(function: &c::Function) -> impl Iterator<Item = &c::Operation> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter().map(|i| &i.operation))
}

fn reachable(functions: &[c::Function], root: usize) -> Result<BTreeSet<usize>> {
    let mut todo = vec![root];
    let mut seen = BTreeSet::new();
    while let Some(index) = todo.pop() {
        if !seen.insert(index) {
            continue;
        }
        let function = functions
            .get(index)
            .ok_or("private vector traversal has an unresolved callee")?;
        todo.extend(
            operations(function).filter_map(|operation| match operation {
                c::Operation::Call { function, .. } => Some(function.0),
                _ => None,
            }),
        );
    }
    Ok(seen)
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

/// Only one fresh, direct, argument-free producer may introduce this
/// traversal owner. Its exact source body is checked before use.
pub(super) fn producer(
    body: &l::StructuredBody,
    witness: &private_observation::Witness<'_>,
) -> Option<l::Id> {
    use l::StatementKind as S;
    let mut inputs = body
        .body
        .statements
        .get(..witness.field.traversal)?
        .windows(2)
        .filter_map(|steps| {
            let (S::StorageLive(id), S::Call(call)) = (&steps[0].kind, &steps[1].kind) else {
                return None;
            };
            let l::Function::Regular(target) = &call.call.func;
            let l::FunctionKind::Fun(callee) = target.kind;
            (*id == witness.field.owner
                && matches!(call.dest.kind,l::PlaceKind::Local(k) if k==*id)
                && call.call.args.is_empty())
            .then_some(callee)
        });
    let id = inputs.next()?;
    inputs.next().is_none().then_some(id)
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

    fn push(function: &mut c::Function, operation: c::Operation) {
        function.blocks[0].instructions.push(c::Instruction {
            result: c::ValueId(0),
            operation,
        });
    }

    #[test]
    fn only_closed_entries_can_establish_the_owned_vector_premise() {
        let rows = c::VectorElement::Record(c::RecordId(0));
        let vector = c::Type::Vector(rows);
        let witnesses = BTreeSet::from([2]);
        let mut caller = function(vec![c::Type::Bool]);
        push(
            &mut caller,
            c::Operation::Call {
                function: c::FunctionId(2),
                arguments: vec![],
            },
        );
        let mut member = function(vec![vector]);
        push(
            &mut member,
            c::Operation::HostCall {
                capability: c::HostCapabilityId(0),
                arguments: vec![],
            },
        );
        let unrelated = function(vec![vector]);
        let source = c::HostCapability {
            name: "source".into(),
            parameters: vec![],
            result: c::Type::WireVector(c::RecordId(0)),
        };
        let mut functions = [caller, unrelated, member];
        assert!(check(&functions, 2, std::slice::from_ref(&source), &witnesses).is_ok());
        assert_eq!(
            check(
                &functions,
                2,
                &[c::HostCapability {
                    result: vector,
                    ..source.clone()
                }],
                &witnesses
            )
            .unwrap_err(),
            "private vector traversal refuses owned host results"
        );
        push(
            &mut functions[2],
            c::Operation::Literal(c::Value::vector(rows, vec![])),
        );
        assert_eq!(
            check(&functions, 2, std::slice::from_ref(&source), &witnesses).unwrap_err(),
            "private vector traversal refuses opaque owned literals"
        );
        push(
            &mut functions[1],
            c::Operation::Call {
                function: c::FunctionId(2),
                arguments: vec![],
            },
        );
        assert_eq!(
            check(&functions, 2, &[source], &witnesses).unwrap_err(),
            "private vector traversal requires closed owned inputs"
        );
    }
}
