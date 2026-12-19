//! Experimental whole-function layer around the existing typed scalar Core.
//! One borrowed byte slice is implicit. No physical registers, jump widths,
//! fused scanner operations or JS syntax occur in the validated bodies.
use super::*;

mod color;
mod factor;
mod js;
mod results;
mod reuse;
mod structured;
mod validate;

#[derive(Debug)]
pub(super) enum Step {
    Label(usize),
    Copy(Slot, Slot),
    Scalar {
        dst: Slot,
        kernel: c::ValidatedFunction,
        args: Vec<Slot>,
    },
    Read {
        dst: Slot,
        index: Slot,
        table: bool,
    },
    Call {
        callee: usize,
        args: Vec<Slot>,
        dst: Slot,
    },
    IfEqual(Slot, Slot, usize),
    Jump(usize),
    Return,
    Trap,
}

#[derive(Debug, Default)]
pub(super) struct Signature {
    id: usize,
    types: BTreeMap<Slot, c::Type>,
    args: Vec<Slot>,
    outputs: Vec<Slot>,
}
#[derive(Default)]
pub(super) struct Draft {
    current: Signature,
    pub(super) body: Vec<Step>,
    functions: Vec<(Signature, Vec<Step>)>,
}
struct Function {
    sig: Signature,
    body: Vec<Step>,
    labels: BTreeMap<usize, usize>,
    flow: Vec<validate::Flow>,
    results: results::Plan,
}
pub(super) struct Module {
    functions: Vec<Function>,
    by_id: BTreeMap<usize, usize>,
    constants: BTreeMap<Slot, u32>,
}

pub(super) fn signature(
    p: &Program,
    id: usize,
    f: &Layout,
    locals: &[(Ty, Slot)],
) -> Result<Signature> {
    let mut types = BTreeMap::new();
    for &(ty, s) in locals {
        let fields = p.record(ty)?;
        if !fields.is_empty() {
            for (i, (_, t)) in fields.iter().enumerate() {
                types.insert(s + i, scalar(*t)?);
            }
        } else {
            let scalar_ty = match ty {
                Slice | Format | StaticRef => continue,
                RefByte => Byte,
                Adt(_) => Word, // validated fieldless enum discriminant
                _ => ty,
            };
            types.insert(s, scalar(scalar_ty)?);
        }
    }
    Ok(Signature {
        id,
        types,
        args: f
            .args
            .iter()
            .filter_map(|&(t, s)| (t != Slice).then_some(s))
            .collect(),
        outputs: (f.output..f.output + f.fields.len().max(1)).collect(),
    })
}
impl Draft {
    pub(super) fn begin(&mut self, sig: Signature) {
        self.current = sig;
    }
    pub(super) fn end(&mut self) {
        self.functions.push((
            std::mem::take(&mut self.current),
            std::mem::take(&mut self.body),
        ));
    }
}

impl Step {
    pub(super) fn scalar(dst: Slot, kernel: c::ValidatedFunction, args: Vec<Slot>) -> Result<Self> {
        // Admit precisely the intersection of both code generators.
        opcode(&kernel)?;
        Ok(Self::Scalar { dst, kernel, args })
    }
    pub(super) fn assemble(&self, code: &mut Vec<Ins>, layouts: &BTreeMap<usize, Layout>) {
        let ins = match self {
            Self::Label(l) => Ins::jump(LABEL, *l, 0, 0),
            Self::Jump(l) => Ins::jump(JMP, *l, 0, 0),
            Self::IfEqual(x, y, l) => Ins::jump(JE, *l, *x, *y),
            Self::Copy(d, x) => Ins::new(MOV, *d, *x, 0),
            Self::Read { dst, index, table } => {
                Ins::new(if *table { TABLE } else { INDEX }, *dst, *index, 0)
            }
            Self::Scalar { dst, kernel, args } => Ins::new(
                opcode(kernel).expect("admitted kernel"),
                *dst,
                args[0],
                args.get(1).copied().unwrap_or(0),
            ),
            Self::Call { callee, args, dst } => {
                let f = &layouts[callee];
                for ((_, d), x) in f.args.iter().filter(|(ty, _)| *ty != Slice).zip(args) {
                    code.push(Ins::new(MOV, *d, *x, 0));
                }
                code.push(Ins::jump(CALL, f.label, 0, 0));
                for i in 0..f.fields.len().max(1) {
                    code.push(Ins::new(MOV, dst + i, f.output + i, 0));
                }
                return;
            }
            Self::Return => Ins::new(RET, 0, 0, 0),
            Self::Trap => Ins::new(TRAP, 0, 0, 0),
        };
        code.push(ins);
    }
}

fn opcode(kernel: &c::ValidatedFunction) -> Result<u8> {
    use c::{Comparison::*, Operation::*, ValueId as V};
    // Code generators use the two parameters in order. A valid general
    // Core function may swap them, return a parameter or have more blocks.
    // Reject all those shapes instead of silently miscompiling them.
    let [block] = kernel.ir().blocks.as_slice() else {
        return Err("kernel blocks".into());
    };
    let [instruction] = block.instructions.as_slice() else {
        return Err("kernel instructions".into());
    };
    if !matches!(block.terminator, c::Terminator::Return(id) if id==instruction.result)
        || block
            .parameters
            .iter()
            .enumerate()
            .any(|(i, (v, _))| *v != V(i))
    {
        return Err("kernel convention".into());
    }
    let arity = match instruction.operation {
        Binary {
            left: V(0),
            right: V(1),
            ..
        }
        | Compare {
            left: V(0),
            right: V(1),
            ..
        } => 2,
        Not(V(0)) | Cast { value: V(0), .. } => 1,
        _ => return Err("kernel operands".into()),
    };
    if block.parameters.len() != arity {
        return Err("kernel arity".into());
    }
    Ok(match instruction.operation {
        Binary {
            op,
            ty: c::UInt::U32,
            overflow: c::Overflow::Checked,
            ..
        } => match op {
            c::Arithmetic::Add => ADD,
            c::Arithmetic::Sub => SUBTRACT,
            c::Arithmetic::Rem => REMAINDER,
            c::Arithmetic::Mul => MULTIPLY,
            _ => return Err("unsupported arithmetic".into()),
        },
        Compare { op, .. } => match op {
            Equal => EQ,
            NotEqual => NE,
            Less => LT,
            Greater => GT,
            _ => return Err("comparison".into()),
        },
        Not(_) => NOT,
        Cast {
            target: c::UInt::Usize | c::UInt::U32,
            ..
        } if matches!(
            kernel.ir().parameters[0],
            c::Type::UInt(c::UInt::U32 | c::UInt::U8)
        ) =>
        {
            MOV
        }
        _ => return Err("unsupported Core op".into()),
    })
}
impl Module {
    pub(super) fn build(&self, p: &mut Program, out: &str) -> Result<()> {
        assert!(p.code.is_empty());
        self.emit_js(p, out)?;
        let mut steps = 0;
        for f in &self.functions {
            for op in &f.body {
                f.results.assemble(op, p);
                steps += 1;
            }
        }
        eprintln!("shared: {} functions, {steps} steps", self.functions.len());
        Ok(())
    }
}
