//! Diagnostic synthetic Core only: no Rust extraction or declaration generation.
//! Emit one explicit pointer profile: `--example unsigned-values -- 32` or `64`.
use core_ir::*;

pub fn fixture(profile: PointerWidth) -> CompilationUnit {
    let scalar = |ty| Type::UInt(ty);
    let identity = |ty| Function {
        parameters: vec![scalar(ty)],
        result: scalar(ty),
        blocks: vec![Block {
            parameters: vec![(ValueId(0), scalar(ty))],
            instructions: vec![Instruction {
                result: ValueId(1),
                operation: Operation::Copy(ValueId(0)),
            }],
            terminator: Terminator::Return(ValueId(1)),
        }],
    };
    let cast = |source, target| {
        let mut function = identity(source);
        function.result = scalar(target);
        function.blocks[0].instructions[0].operation = Operation::Cast {
            value: ValueId(0),
            target,
        };
        function
    };
    let full_width = Function {
        parameters: vec![],
        result: scalar(UInt::Usize),
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![Instruction {
                result: ValueId(0),
                operation: Operation::Literal(Value::UInt {
                    ty: UInt::Usize,
                    value: match profile {
                        PointerWidth::Bits32 => u32::MAX.into(),
                        PointerWidth::Bits64 => u64::MAX,
                    },
                }),
            }],
            terminator: Terminator::Return(ValueId(0)),
        }],
    };
    let equal_size = Function {
        parameters: vec![scalar(UInt::Usize); 2],
        result: Type::Bool,
        blocks: vec![Block {
            parameters: vec![
                (ValueId(0), scalar(UInt::Usize)),
                (ValueId(1), scalar(UInt::Usize)),
            ],
            instructions: vec![Instruction {
                result: ValueId(2),
                operation: Operation::Compare {
                    ty: scalar(UInt::Usize),
                    op: Comparison::Equal,
                    left: ValueId(0),
                    right: ValueId(1),
                },
            }],
            terminator: Terminator::Return(ValueId(2)),
        }],
    };
    let members = vec![
        ("byte", identity(UInt::U8)),
        ("size", identity(UInt::Usize)),
        ("full_width", full_width),
        ("widen_byte", cast(UInt::U8, UInt::Usize)),
        ("widen_word", cast(UInt::U32, UInt::Usize)),
        ("narrow_byte", cast(UInt::Usize, UInt::U8)),
        ("narrow_word", cast(UInt::Usize, UInt::U32)),
        ("equal_size", equal_size),
    ];
    let exports = members
        .iter()
        .enumerate()
        .map(|(index, (name, _))| Export {
            name: (*name).into(),
            function: FunctionId(index),
        })
        .collect();
    CompilationUnit::validate(
        members.into_iter().map(|(_, function)| function).collect(),
        exports,
        Boundary::CheckedRustScalars,
        profile,
    )
    .expect("valid synthetic unsigned fixture")
}

#[cfg(not(test))]
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let profile = match std::env::args().nth(1).as_deref() {
        Some("32") => PointerWidth::Bits32,
        Some("64") => PointerWidth::Bits64,
        _ => return Err("expected explicit pointer profile: 32 or 64".into()),
    };
    print!("{}", backend_js::lower_unit(&fixture(profile))?.source());
    Ok(())
}
