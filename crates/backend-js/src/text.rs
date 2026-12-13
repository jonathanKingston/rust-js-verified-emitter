//! AST-built Rust text operations on an admitted primitive string.
use core_ir::RUST_WHITE_SPACE_RANGES;
use js_tooling::{Binary, BuildError, Expr, ModuleBuilder, Stmt, Symbol};

pub(crate) fn trim_helper(
    module: &mut ModuleBuilder,
    declarations: &mut Vec<Stmt>,
) -> Result<Symbol, BuildError> {
    let whitespace = module.symbol("rustWhitespace")?;
    let character = module.symbol("character")?;
    let mut tests = Vec::new();
    for (first, last) in RUST_WHITE_SPACE_RANGES {
        let accepted = vec![Stmt::return_(Expr::boolean(true))];
        if first == last {
            tests.push(Stmt::if_else(
                Expr::binary(Binary::Equal, Expr::local(&character), Expr::string(first)),
                accepted,
                vec![],
            ));
        } else {
            tests.push(Stmt::if_else(
                Expr::binary(
                    Binary::GreaterEqual,
                    Expr::local(&character),
                    Expr::string(first),
                ),
                vec![Stmt::if_else(
                    Expr::binary(
                        Binary::LessEqual,
                        Expr::local(&character),
                        Expr::string(last),
                    ),
                    accepted,
                    vec![],
                )],
                vec![],
            ));
        }
    }
    tests.push(Stmt::return_(Expr::boolean(false)));
    declarations.push(Stmt::function(&whitespace, vec![character], tests));

    let function = module.symbol("trimRustStr")?;
    let input = module.symbol("input")?;
    let index = module.numeric_index("index")?;
    let unit = module.symbol("unit")?;
    let kept = module.symbol("kept")?;
    let pending = module.symbol("pendingWhitespace")?;
    let plus = |left: &Symbol, right: &Symbol| {
        Expr::binary(Binary::Add, Expr::local(left), Expr::local(right))
    };
    // Keep whitespace only once a later character proves it was interior.
    // Every whitespace scalar is a single UTF-16 unit; neither half of a
    // surrogate pair matches the predicate, so pairs survive intact.
    let body = vec![
        Stmt::mutable(&kept, Expr::string("")),
        Stmt::mutable(&pending, Expr::string("")),
        Stmt::for_each_index(
            &input,
            &index,
            vec![
                Stmt::constant(&unit, Expr::indexed_read(&input, &index)),
                Stmt::if_else(
                    Expr::call(Expr::local(&whitespace), vec![Expr::local(&unit)]),
                    vec![
                        Stmt::if_else(
                            Expr::binary(Binary::NotEqual, Expr::local(&kept), Expr::string("")),
                            vec![Stmt::assign(&pending, plus(&pending, &unit))],
                            vec![],
                        ),
                        Stmt::continue_(),
                    ],
                    vec![],
                ),
                Stmt::assign(
                    &kept,
                    Expr::binary(Binary::Add, plus(&kept, &pending), Expr::local(&unit)),
                ),
                Stmt::assign(&pending, Expr::string("")),
            ],
        ),
        Stmt::return_(Expr::local(&kept)),
    ];
    declarations.push(Stmt::function(&function, vec![input], body));
    Ok(function)
}

pub(crate) fn replace_helper(
    m: &mut ModuleBuilder,
    declarations: &mut Vec<Stmt>,
) -> Result<Symbol, BuildError> {
    let function = m.symbol("replaceRustStr")?;
    let text = m.symbol("input")?;
    let pattern = m.symbol("pattern")?;
    let replacement = m.symbol("replacement")?;
    let output = m.symbol("output")?;
    let index = m.numeric_index("index")?;
    let code = m.symbol("unit")?;
    let rest = m.symbol("remaining")?;
    let found = m.symbol("found")?;
    let plus = |right| Expr::binary(Binary::Add, Expr::local(&output), right);
    // For an empty pattern, emit before each scalar and once at the end.
    // A low surrogate is the only noninitial code unit in well-formed text.
    let empty = vec![
        Stmt::for_each_index(
            &text,
            &index,
            vec![
                Stmt::constant(&code, Expr::text_code_unit(&text, &index)),
                Stmt::if_else(
                    Expr::logical_or(
                        Expr::binary(Binary::Less, Expr::local(&code), Expr::number(0xdc00)?),
                        Expr::binary(Binary::Greater, Expr::local(&code), Expr::number(0xdfff)?),
                    ),
                    vec![Stmt::assign(&output, plus(Expr::local(&replacement)))],
                    vec![],
                ),
                Stmt::assign(&output, plus(Expr::indexed_read(&text, &index))),
            ],
        ),
        Stmt::return_(plus(Expr::local(&replacement))),
    ];
    // A nonempty well-formed pattern always advances. Do not rescan inserted
    // text or interpret dollar substitutions in a replacement string.
    let body = vec![
        Stmt::mutable(&output, Expr::string("")),
        Stmt::if_else(
            Expr::binary(Binary::Equal, Expr::local(&pattern), Expr::string("")),
            empty,
            vec![],
        ),
        Stmt::mutable(&rest, Expr::local(&text)),
        Stmt::while_(
            Expr::boolean(true),
            vec![
                Stmt::constant(&found, Expr::text_index_of(&rest, &pattern)),
                Stmt::if_else(
                    Expr::binary(Binary::Less, Expr::local(&found), Expr::number(0)?),
                    vec![Stmt::return_(plus(Expr::local(&rest)))],
                    vec![],
                ),
                Stmt::assign(
                    &output,
                    Expr::binary(
                        Binary::Add,
                        plus(Expr::text_before_match(&rest, &found)),
                        Expr::local(&replacement),
                    ),
                ),
                Stmt::assign(&rest, Expr::text_after_match(&rest, &found, &pattern)),
            ],
        ),
    ];
    declarations.push(Stmt::function(
        &function,
        vec![text, pattern, replacement],
        body,
    ));
    Ok(function)
}

// Only a closed public producer can give its native receiver to JS. No
// private caller may ever see a value changed by a user-supplied push.
pub(super) fn fresh_text_exports(
    unit: &core_ir::CompilationUnit,
) -> std::collections::BTreeSet<usize> {
    use core_ir::{Boundary, Operation, Terminator, Type, VectorElement};
    let mut fresh = std::collections::BTreeSet::new();
    if unit.boundary() != Boundary::CheckedRustStrings || !unit.host_capabilities().is_empty() {
        return fresh;
    }
    for export in unit.exports() {
        let id = export.function.0;
        let ir = unit.functions()[id].ir();
        let [block] = ir.blocks.as_slice() else {
            continue;
        };
        let Some((empty, rest)) = block.instructions.split_first() else {
            continue;
        };
        if ir.result != Type::Vector(VectorElement::String)
            || !matches!(
                empty.operation,
                Operation::VectorEmpty(VectorElement::String)
            )
        {
            continue;
        }
        let result = match (ir.parameters.as_slice(), block.parameters.as_slice(), rest) {
            ([], [], []) => empty.result,
            ([Type::String], [(arg, Type::String)], [push]) if matches!(push.operation,Operation::VectorAppend{vector,value} if vector==empty.result && value==*arg) => {
                push.result
            }
            ([Type::Str], [(arg, Type::Str)], [copy, push])
                if matches!(copy.operation,Operation::StringFromStr(x) if x==*arg)
                    && matches!(push.operation,Operation::VectorAppend{vector,value} if vector==empty.result && value==copy.result) =>
            {
                push.result
            }
            _ => continue,
        };
        if matches!(block.terminator,Terminator::Return(x) if x==result) {
            fresh.insert(id);
        }
    }
    if !fresh.is_empty() {
        for f in unit.functions() {
            for b in &f.ir().blocks {
                for step in &b.instructions {
                    if let Operation::Call { function, .. } = step.operation {
                        fresh.remove(&function.0);
                    }
                }
            }
        }
    }
    fresh
}

/// The normal string guard has already run. Conversion from a validated
/// borrowed string is identity here. Preserve method lookup, receiver,
/// ignored return value, throws and any mutations the call made.
pub(super) fn fresh_vector(
    module: &mut ModuleBuilder,
    entry: &Symbol,
    ir: &core_ir::Function,
) -> Result<Stmt, BuildError> {
    if ir.parameters.is_empty() {
        return Ok(Stmt::function(
            entry,
            vec![],
            vec![Stmt::return_(Expr::record(vec![]))],
        ));
    }
    let input = module.symbol("text")?;
    let array = module.symbol("array")?;
    Ok(Stmt::function(
        entry,
        vec![input.clone()],
        vec![
            Stmt::constant(&array, Expr::record(vec![])),
            Stmt::expression(Expr::array_push_one(&array, Expr::local(&input))),
            Stmt::return_(Expr::local(&array)),
        ],
    ))
}

#[cfg(test)]
mod fresh_tests {
    use super::fresh_text_exports;
    use core_ir::{
        Block, Boundary, CompilationUnit, Export, Function, FunctionId, Instruction, Operation,
        PointerWidth, Terminator, Type, ValueId, VectorElement,
    };

    fn producer() -> Function {
        let v = ValueId;
        Function {
            parameters: vec![Type::Str],
            result: Type::Vector(VectorElement::String),
            blocks: vec![Block {
                parameters: vec![(v(5), Type::Str)],
                instructions: vec![
                    Instruction {
                        result: v(9),
                        operation: Operation::VectorEmpty(VectorElement::String),
                    },
                    Instruction {
                        result: v(12),
                        operation: Operation::StringFromStr(v(5)),
                    },
                    Instruction {
                        result: v(13),
                        operation: Operation::VectorAppend {
                            vector: v(9),
                            value: v(12),
                        },
                    },
                ],
                terminator: Terminator::Return(v(13)),
            }],
        }
    }

    #[test]
    fn requires_the_only_append_and_no_internal_caller() {
        let export = Export {
            name: "singleton".into(),
            function: FunctionId(0),
        };
        let classify = |functions| {
            let unit = CompilationUnit::validate(
                functions,
                vec![export.clone()],
                Boundary::CheckedRustStrings,
                PointerWidth::Bits64,
            )
            .unwrap();
            fresh_text_exports(&unit)
        };
        assert_eq!(
            classify(vec![producer()]).into_iter().collect::<Vec<_>>(),
            [0]
        );
        let mut direct = producer();
        direct.parameters = vec![Type::String];
        direct.blocks[0].parameters[0].1 = Type::String;
        direct.blocks[0].instructions.remove(1);
        direct.blocks[0].instructions[1].operation = Operation::VectorAppend {
            vector: ValueId(9),
            value: ValueId(5),
        };
        assert!(classify(vec![direct.clone()]).contains(&0));
        direct.blocks[0].terminator = Terminator::Return(ValueId(9));
        assert!(classify(vec![direct.clone()]).is_empty());
        direct.blocks[0].instructions.truncate(1);
        assert!(classify(vec![direct.clone()]).is_empty());
        direct.parameters.clear();
        direct.blocks[0].parameters.clear();
        assert!(classify(vec![direct]).contains(&0));

        let mut empty = producer();
        empty.blocks[0].terminator = Terminator::Return(ValueId(9));
        assert!(classify(vec![empty]).is_empty());
        let mut extra = producer();
        extra.blocks[0].instructions.push(Instruction {
            result: ValueId(14),
            operation: Operation::StringFromStr(ValueId(5)),
        });
        assert!(classify(vec![extra]).is_empty());
        let mut caller = producer();
        caller.blocks[0].instructions = vec![Instruction {
            result: ValueId(13),
            operation: Operation::Call {
                function: FunctionId(0),
                arguments: vec![ValueId(5)],
            },
        }];
        assert!(classify(vec![producer(), caller]).is_empty());
    }
}
