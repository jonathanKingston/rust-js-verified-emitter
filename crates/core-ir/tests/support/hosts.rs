//! A DOM-shaped host fixture: scalar js-dom members through `./dom-checked.mjs`.
//! Handles are u32, matching the generated js-dom wire ABI.
#![allow(dead_code)]
use core_ir::*;

pub const MODULE: &str = "./dom-checked.mjs";

/// Host imports in the same contract spelling as `dom-idl-signatures.json`.
pub fn imports() -> Vec<HostImport> {
    [
        ("dom_first_child", &["u32"][..], "u32"),
        ("dom_append", &["u32", "u32"][..], "unit"),
        ("dom_is_connected", &["u32"][..], "bool"),
    ]
    .into_iter()
    .map(|(name, params, result)| HostImport::from_contract(MODULE, name, params, result).unwrap())
    .collect()
}
pub const FIRST_CHILD: HostId = HostId(0);
pub const APPEND: HostId = HostId(1);
pub const IS_CONNECTED: HostId = HostId(2);

fn id(n: usize) -> ValueId {
    ValueId(n)
}
fn host(result: usize, import: HostId, arguments: &[usize]) -> Instruction {
    Instruction {
        result: id(result),
        operation: Operation::HostCall {
            capability: import,
            arguments: arguments.iter().copied().map(id).collect(),
        },
    }
}

/// `fn move_first(parent: u32, target: u32) -> bool`:
/// moves `parent`'s first child into `target`, returning whether it is
/// connected afterwards; panics if the child handle is zero.
pub fn move_first() -> Function {
    let u32 = Type::UInt(UInt::U32);
    Function {
        parameters: vec![u32, u32],
        result: Type::Bool,
        blocks: vec![
            Block {
                parameters: vec![(id(0), u32), (id(1), u32)],
                instructions: vec![
                    host(2, FIRST_CHILD, &[0]),
                    Instruction {
                        result: id(3),
                        operation: Operation::Literal(Value::UInt {
                            ty: UInt::U32,
                            value: 0,
                        }),
                    },
                    Instruction {
                        result: id(4),
                        operation: Operation::Compare {
                            ty: u32,
                            op: Comparison::Equal,
                            left: id(2),
                            right: id(3),
                        },
                    },
                ],
                terminator: Terminator::Branch {
                    condition: id(4),
                    yes: Edge {
                        target: BlockId(1),
                        arguments: vec![],
                    },
                    no: Edge {
                        target: BlockId(2),
                        arguments: vec![id(1), id(2)],
                    },
                },
            },
            Block {
                parameters: vec![],
                instructions: vec![],
                terminator: Terminator::Trap(Trap::Explicit),
            },
            Block {
                parameters: vec![(id(5), u32), (id(6), u32)],
                instructions: vec![host(7, APPEND, &[5, 6]), host(8, IS_CONNECTED, &[6])],
                terminator: Terminator::Return(id(8)),
            },
        ],
    }
}

pub fn unit(profile: PointerWidth) -> Result<CompilationUnit, UnitError> {
    CompilationUnit::validate_with_scalar_host_imports(
        vec![move_first()],
        vec![Export {
            name: "move_first".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        profile,
        vec![],
        &imports(),
    )
}
