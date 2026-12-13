//! A closed live vector boundary. The host is scoped to exactly one
//! guarded receiver per invocation. Neither the receiver nor a reference
//! to its contents can flow through ordinary scalar SSA values.
use crate::{
    Block, BlockId, Boundary, Comparison, CompilationUnit, Edge, Export, Function, FunctionId,
    HostCapability, HostCapabilityId, Instruction, Operation, PointerWidth, Terminator, Trap, Type,
    UInt, UnitError, Value, ValueId,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    Read(u32),
    ReadArgument,
    Remove(u32),
    ReturnOwned,
    PushOwned,
    PushBorrowed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    Length,
    Read,
    Remove,
    Push,
}

/// Element authority is independent of the index type. A dynamic index
/// remains a u32 even when the receiver stores booleans.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Element {
    U32,
    Bool,
}

impl Element {
    fn ty(self) -> Type {
        match self {
            Self::U32 => WORD,
            Self::Bool => Type::Bool,
        }
    }
}

const WORD: Type = Type::UInt(UInt::U32);
const SIZE: Type = Type::UInt(UInt::Usize);

impl Effect {
    fn contract(self, element: Element) -> HostCapability {
        let (name, parameters, result) = match self {
            Self::Length => ("word_vec_length", vec![], SIZE),
            Self::Read => ("word_vec_element", vec![SIZE], element.ty()),
            Self::Remove => ("word_vec_remove", vec![SIZE], element.ty()),
            Self::Push => ("word_vec_push", vec![element.ty()], Type::Unit),
        };
        HostCapability {
            name: name.into(),
            parameters,
            result,
        }
    }
}

/// Keep the public return convention, private kernel and allowed host
/// operations inseparable. Direct transfers and owned pushes return the
/// captured receiver after a successful unit result, without another read.
#[derive(Debug)]
pub struct Entry {
    action: Action,
    element: Element,
    core: CompilationUnit,
    effects: &'static [Effect],
}

impl Entry {
    pub fn new(name: String, action: Action, profile: PointerWidth) -> Result<Self, UnitError> {
        Self::typed(name, action, Element::U32, profile)
    }

    pub fn typed(
        name: String,
        action: Action,
        element: Element,
        profile: PointerWidth,
    ) -> Result<Self, UnitError> {
        let v = ValueId;
        let call = |result, id, arguments| Instruction {
            result: v(result),
            operation: Operation::HostCall {
                capability: HostCapabilityId(id),
                arguments,
            },
        };
        let (function, effects): (Function, &'static [Effect]) = match action {
            Action::ReturnOwned => (
                Function {
                    parameters: vec![],
                    result: Type::Unit,
                    blocks: vec![Block {
                        parameters: vec![],
                        instructions: vec![Instruction {
                            result: v(0),
                            operation: Operation::Literal(Value::Unit),
                        }],
                        terminator: Terminator::Return(v(0)),
                    }],
                },
                &[],
            ),
            Action::Read(_) | Action::ReadArgument | Action::Remove(_) => {
                let (parameters, inputs, index) =
                    if let Action::Read(index) | Action::Remove(index) = action {
                        (
                            vec![],
                            vec![],
                            Operation::Literal(Value::UInt {
                                ty: UInt::Usize,
                                value: index.into(),
                            }),
                        )
                    } else {
                        (
                            vec![WORD],
                            vec![(v(5), WORD)],
                            Operation::Cast {
                                value: v(5),
                                target: UInt::Usize,
                            },
                        )
                    };
                (
                    Function {
                        parameters,
                        result: element.ty(),
                        blocks: vec![
                            Block {
                                parameters: inputs,
                                instructions: vec![
                                    Instruction {
                                        result: v(0),
                                        operation: index,
                                    },
                                    call(1, 0, vec![]),
                                    Instruction {
                                        result: v(2),
                                        operation: Operation::Compare {
                                            ty: SIZE,
                                            op: Comparison::Less,
                                            left: v(0),
                                            right: v(1),
                                        },
                                    },
                                ],
                                terminator: Terminator::Branch {
                                    condition: v(2),
                                    yes: Edge {
                                        target: BlockId(1),
                                        arguments: vec![v(0)],
                                    },
                                    no: Edge {
                                        target: BlockId(2),
                                        arguments: vec![],
                                    },
                                },
                            },
                            Block {
                                parameters: vec![(v(3), SIZE)],
                                instructions: vec![call(4, 1, vec![v(3)])],
                                terminator: Terminator::Return(v(4)),
                            },
                            Block {
                                parameters: vec![],
                                instructions: vec![],
                                terminator: Terminator::Trap(Trap::IndexOutOfBounds),
                            },
                        ],
                    },
                    if matches!(action, Action::Remove(_)) {
                        &[Effect::Length, Effect::Remove]
                    } else {
                        &[Effect::Length, Effect::Read]
                    },
                )
            }
            Action::PushOwned | Action::PushBorrowed => (
                Function {
                    parameters: vec![element.ty()],
                    result: Type::Unit,
                    blocks: vec![Block {
                        parameters: vec![(v(0), element.ty())],
                        instructions: vec![call(1, 0, vec![v(0)])],
                        terminator: Terminator::Return(v(1)),
                    }],
                },
                &[Effect::Push],
            ),
        };
        let core = CompilationUnit::validate_with_hosts(
            vec![function],
            vec![Export {
                name,
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
            vec![],
            vec![],
            effects.iter().map(|e| e.contract(element)).collect(),
        )?;
        Ok(Self {
            action,
            element,
            core,
            effects,
        })
    }

    pub fn element(&self) -> Element {
        self.element
    }

    pub fn action(&self) -> Action {
        self.action
    }
    pub fn core(&self) -> &CompilationUnit {
        &self.core
    }
    pub fn effects(&self) -> &[Effect] {
        self.effects
    }
}
