//! A public Result followed by checked scalar arguments. Keep the owned match as a checked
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
    /// One payload binding immediately followed by a primitive projection.
    RecordField(ResultArm, usize),
}

#[derive(Debug)]
pub struct Entry {
    owned: ValidatedFunction,
    kernel: CompilationUnit,
    layout: ResultType,
    effects: Vec<Observation>,
}

fn record_scalar(ty: Type) -> bool {
    matches!(ty, Type::Bool | Type::UInt(UInt::U32) | Type::I32)
}

fn scalar(ty: Type) -> bool {
    record_scalar(ty) || ty == Type::F64
}

impl Entry {
    pub fn new(name: String, ir: Function, profile: PointerWidth) -> Result<Self, String> {
        Self::with_records(name, ir, profile, &[])
    }

    pub fn with_records(
        name: String,
        mut ir: Function,
        profile: PointerWidth,
        records: &[crate::RecordLayout],
    ) -> Result<Self, String> {
        crate::records::validate_layouts(records).map_err(|e| e.to_string())?;
        if records.iter().any(|r| {
            r.fields.is_empty()
                || r.fields
                    .iter()
                    .any(|f| f.name.is_empty() || f.name == "__proto__" || !record_scalar(f.ty))
        }) {
            return Err(REFUSE.into());
        }
        let owned = ir
            .clone()
            .validate_in(
                profile,
                &[],
                &records.into(),
                &std::sync::Arc::from([]),
                &[],
                false,
            )
            .map_err(|e| e.to_string())?;
        let [Type::Result(layout), tail @ ..] = ir.parameters.as_slice() else {
            return Err(REFUSE.into());
        };
        let layout = *layout;
        // No text read or transfer is licensed by an ignored payload.
        // The checked scalar match only observes its tag and the u32 arm.
        let word = Type::UInt(UInt::U32);
        let arms = [ResultArm::Ok, ResultArm::Err].map(|arm| layout.payload(arm));
        if arms.contains(&Type::String)
            && (!arms.contains(&word) || ir.result != word || !tail.is_empty())
        {
            return Err(REFUSE.into());
        }
        let returned = match ir.result {
            Type::Result(out)
                if [ResultArm::Ok, ResultArm::Err]
                    .iter()
                    .all(|&arm| matches!(out.payload(arm), Type::UInt(UInt::U32) | Type::Bool)) =>
            {
                Some(out)
            }
            ty if scalar(ty) => None,
            _ => return Err(REFUSE.into()),
        };
        if !tail.iter().copied().all(scalar)
            || ![ResultArm::Ok, ResultArm::Err].into_iter().all(|arm| {
                scalar(layout.payload(arm))
                    || matches!(
                        layout.payload(arm),
                        Type::Unit | Type::Record(_) | Type::String
                    )
            })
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
        // Both owned edges must carry the receiver and every scalar,
        // in that order. The live kernel removes only the receiver.
        let arguments = head
            .parameters
            .iter()
            .map(|(id, _)| *id)
            .collect::<Vec<_>>();
        if !head.instructions.is_empty()
            || head.parameters.first() != Some(&(input, Type::Result(layout)))
            || ok.target.0 != 1
            || err.target.0 != 2
            || ok.arguments != arguments
            || err.arguments != arguments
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
            arguments: arguments[1..].to_vec(),
        };
        ir.parameters.remove(0);
        head.parameters.remove(0);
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
            let [(payload, ty), (_, receiver), ..] = block.parameters.as_slice() else {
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
            if matches!(ty, Type::Record(_)) {
                // Fuse only the adjacent binding and projection. Nothing
                // may run between them. Removing the binding also makes
                // any second use of that record fail live revalidation.
                let [capture, access, ..] = block.instructions.as_mut_slice() else {
                    return Err(REFUSE.into());
                };
                let Operation::RecordField { record, field } = access.operation else {
                    return Err(REFUSE.into());
                };
                if !matches!(capture.operation,Operation::Copy(id) if id==*payload)
                    || record != capture.result
                    || !scalar(ir.result)
                {
                    return Err(REFUSE.into());
                }
                access.operation = observe(effects.len());
                effects.push(Observation::RecordField(arm, field));
                block.instructions.remove(0);
                block.parameters.drain(..2);
                continue;
            }
            let mut capability = None;
            for instr in &mut block.instructions {
                if matches!(instr.operation,Operation::Copy(id) if id==*payload) {
                    if *ty == Type::String {
                        return Err(REFUSE.into());
                    }
                    let i = capability.get_or_insert_with(|| {
                        effects.push(Observation::Field(arm));
                        effects.len() - 1
                    });
                    instr.operation = observe(*i);
                }
            }
            // Any remaining whole-Result use or unmarked payload use must
            // now be unbound. Revalidate rather than trusting the transform.
            block.parameters.drain(..2);
        }
        let capabilities = effects
            .iter()
            .map(|effect| {
                let (key, result) = match *effect {
                    Observation::IsOk => ("is_ok", Type::Bool),
                    Observation::RecordField(arm, index) => {
                        let Type::Record(id) = layout.payload(arm) else {
                            return Err(REFUSE.to_owned());
                        };
                        let field = records
                            .get(id.0)
                            .and_then(|r| r.fields.get(index))
                            .ok_or(REFUSE)?;
                        (
                            if arm == ResultArm::Ok {
                                "ok_field"
                            } else {
                                "err_field"
                            },
                            field.ty,
                        )
                    }
                    Observation::Field(ResultArm::Ok) => ("ok", layout.payload(ResultArm::Ok)),
                    Observation::Field(ResultArm::Err) => ("err", layout.payload(ResultArm::Err)),
                };
                Ok(HostCapability {
                    name: format!("live_result_{key}"),
                    parameters: vec![],
                    result,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        // Keep the live Result private. Only the packed wrapper can be
        // exported. It calls the observed kernel once, then the same
        // checked two-slot packer used by ordinary Result producers.

        let kernel = if returned.is_some() {
            crate::result_packing::packed_unit(
                name,
                ir,
                profile,
                Boundary::CheckedRustScalars,
                capabilities,
            )?
        } else {
            CompilationUnit::validate_with_hosts(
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
            .map_err(|e| e.to_string())?
        };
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
    pub fn record(&self, arm: ResultArm) -> Option<&crate::RecordLayout> {
        let Type::Record(id) = self.layout.payload(arm) else {
            return None;
        };
        self.owned.records.get(id.0)
    }
    pub fn effects(&self) -> &[Observation] {
        &self.effects
    }
    pub fn layout(&self) -> ResultType {
        self.layout
    }
}
