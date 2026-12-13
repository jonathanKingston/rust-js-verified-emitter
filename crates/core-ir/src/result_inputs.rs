//! A single public Result argument. Keep the owned match as a checked
//! witness. The live kernel asks the caller for its tag, then observes a
//! payload only at an explicit source projection on that selected arm.
use crate::{
    Boundary, CompilationUnit, Export, Function, FunctionId, HostCapability, HostCapabilityId,
    Instruction, Operation, PointerWidth, ResultArm, ResultType, Terminator, Type, UInt,
    ValidatedFunction,
};

const REFUSE: &str = "expected one direct scalar Result match";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Observation {
    IsOk,
    Field(ResultArm),
}

#[derive(Debug)]
pub struct Entry {
    owned: ValidatedFunction,
    kernel: CompilationUnit,
    layout: ResultType,
    effects: Vec<Observation>,
}

fn scalar(ty: Type) -> bool {
    matches!(ty, Type::Bool | Type::UInt(UInt::U32))
}

impl Entry {
    pub fn new(name: String, mut ir: Function, profile: PointerWidth) -> Result<Self, String> {
        let owned = ir.clone().validate(profile).map_err(|e| e.to_string())?;
        let [Type::Result(layout)] = ir.parameters.as_slice() else {
            return Err(REFUSE.into());
        };
        let layout = *layout;
        if !scalar(ir.result)
            || ![ResultArm::Ok, ResultArm::Err]
                .into_iter()
                .all(|arm| scalar(layout.payload(arm)))
        {
            return Err(REFUSE.into());
        }
        let [head, yes, no] = ir.blocks.as_mut_slice() else {
            return Err(REFUSE.into());
        };
        let Terminator::MatchResult { result, ok, err } = &head.terminator else {
            return Err(REFUSE.into());
        };
        let input = *result;
        if !head.instructions.is_empty()
            || head.parameters != [(input, Type::Result(layout))]
            || ok.target.0 != 1
            || err.target.0 != 2
            || ok.arguments != [input]
            || err.arguments != [input]
        {
            return Err(REFUSE.into());
        }
        let mut effects = vec![Observation::IsOk];
        let observe = |i| Operation::HostCall {
            capability: HostCapabilityId(i),
            arguments: vec![],
        };
        let successor = |target| crate::Edge {
            target,
            arguments: vec![],
        };
        ir.parameters.clear();
        head.parameters.clear();
        head.instructions.push(Instruction {
            result: input,
            operation: observe(0),
        });
        head.terminator = Terminator::Branch {
            condition: input,
            yes: successor(ok.target),
            no: successor(err.target),
        };
        for (block, arm) in [(yes, ResultArm::Ok), (no, ResultArm::Err)] {
            let [(payload, ty), (_, receiver)] = block.parameters.as_slice() else {
                return Err(REFUSE.into());
            };
            if *ty != layout.payload(arm)
                || *receiver != Type::Result(layout)
                || !matches!(
                    block.terminator,
                    Terminator::Return(_) | Terminator::Trap(crate::Trap::Explicit)
                )
            {
                return Err(REFUSE.into());
            }
            let mut capability = None;
            for instr in &mut block.instructions {
                if matches!(instr.operation,Operation::Copy(id) if id==*payload) {
                    let i = capability.get_or_insert_with(|| {
                        effects.push(Observation::Field(arm));
                        effects.len() - 1
                    });
                    instr.operation = observe(*i);
                }
            }
            // Any remaining whole-Result use or unmarked payload use must
            // now be unbound. Revalidate rather than trusting the transform.
            block.parameters.clear();
        }
        let capabilities = effects
            .iter()
            .map(|effect| {
                let (key, result) = match *effect {
                    Observation::IsOk => ("is_ok", Type::Bool),
                    Observation::Field(ResultArm::Ok) => ("ok", layout.payload(ResultArm::Ok)),
                    Observation::Field(ResultArm::Err) => ("err", layout.payload(ResultArm::Err)),
                };
                HostCapability {
                    name: format!("live_result_{key}"),
                    parameters: vec![],
                    result,
                }
            })
            .collect();
        let kernel = CompilationUnit::validate_with_hosts(
            vec![ir],
            vec![Export {
                name,
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
            vec![],
            vec![],
            capabilities,
        )
        .map_err(|e| e.to_string())?;
        Ok(Self {
            owned,
            kernel,
            layout,
            effects,
        })
    }
    pub fn owned(&self) -> &ValidatedFunction {
        &self.owned
    }
    pub fn core(&self) -> &CompilationUnit {
        &self.kernel
    }
    pub fn effects(&self) -> &[Observation] {
        &self.effects
    }
    pub fn layout(&self) -> ResultType {
        self.layout
    }
}
