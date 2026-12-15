//! Two ways an immutable optional record can cross the unhosted boundary.
//! Keep a borrow of the checked unit so the projection schedule and the
//! layouts used by the backend cannot be replaced after validation.
use crate::{
    Block, Boundary, CompilationUnit, Function, Operation, RecordId, Terminator, Type, UInt, Value,
};

const BAD: &str = "expected a direct optional record projection or fresh construction";

#[derive(Debug)]
pub enum Role {
    Project {
        record: RecordId,
        field: usize,
        absent: Value,
    },
    Construct(RecordId),
}

#[derive(Debug)]
pub struct Checked<'a> {
    unit: &'a CompilationUnit,
    roles: Vec<Role>,
}

fn scalar(ty: Type) -> bool {
    matches!(ty, Type::Bool | Type::UInt(UInt::U32))
}

// Only an uninterrupted chain of SSA copies of the first observation may
// precede the return. A second field read is observable even if unused.
fn single_read(block: &Block) -> Option<&Operation> {
    let (head, rest) = block.instructions.split_first()?;
    let mut id = head.result;
    for i in rest {
        if !matches!(i.operation, Operation::Copy(source) if source == id) {
            return None;
        }
        id = i.result;
    }
    matches!(block.terminator, Terminator::Return(v) if v == id).then_some(&head.operation)
}

fn project(ir: &Function, record: RecordId) -> Option<Role> {
    let [head, _, _] = ir.blocks.as_slice() else {
        return None;
    };
    let Terminator::MatchOptionalRecord { option, some, none } = &head.terminator else {
        return None;
    };
    if !head.instructions.is_empty()
        || head.parameters != [(*option, Type::OptionalRecord(record))]
        || !some.arguments.is_empty()
        || none.arguments != [*option]
        || !scalar(ir.result)
        || some.target == none.target
        || some.target.0 == 0
        || none.target.0 == 0
    {
        return None;
    }
    let present = ir.blocks.get(some.target.0)?;
    let [(payload, Type::Record(id))] = present.parameters.as_slice() else {
        return None;
    };
    let Operation::RecordField {
        record: receiver,
        field,
    } = single_read(present)?
    else {
        return None;
    };
    let Operation::Literal(absent) = single_read(ir.blocks.get(none.target.0)?)? else {
        return None;
    };
    if *id != record || payload != receiver {
        return None;
    }
    Some(Role::Project {
        record,
        field: *field,
        absent: absent.clone(),
    })
}

fn constructor(ir: &Function, record: RecordId) -> bool {
    // Only scalar parameters enter this kernel. Every Some must wrap a
    // private allocation from this invocation, never an argument or host.
    ir.parameters.iter().copied().all(scalar)
        && ir.blocks.iter().all(|b| {
            b.instructions.iter().all(|i| match &i.operation {
                Operation::Literal(Value::Bool(_) | Value::UInt { ty: UInt::U32, .. })
                | Operation::Copy(_)
                | Operation::OptionalRecordSome(_) => true,
                Operation::Record { record: id, .. } | Operation::OptionalRecordNone(id) => {
                    *id == record
                }
                _ => false,
            }) && matches!(
                b.terminator,
                Terminator::Return(_) | Terminator::Jump(_) | Terminator::Branch { .. }
            )
        })
}

impl<'a> Checked<'a> {
    pub fn new(unit: &'a CompilationUnit) -> Result<Self, String> {
        if unit.boundary() != Boundary::CheckedRustScalars
            || unit.external_abi().is_some()
            || !unit.host_capabilities().is_empty()
            || !unit.enums().is_empty()
            || unit.records().iter().any(|r| {
                r.fields.is_empty()
                    || r.fields
                        .iter()
                        .any(|f| !scalar(f.ty) || f.name == "__proto__")
            })
        {
            return Err(BAD.into());
        }
        let mut roles = Vec::new();
        for f in unit.functions() {
            let ir = f.ir();
            roles.push(match (ir.parameters.as_slice(), ir.result) {
                ([Type::OptionalRecord(id)], _) => project(ir, *id).ok_or(BAD)?,
                (_, Type::OptionalRecord(id)) if constructor(ir, id) => Role::Construct(id),
                _ => return Err(BAD.into()),
            });
        }
        Ok(Self { unit, roles })
    }
    pub fn unit(&self) -> &CompilationUnit {
        self.unit
    }
    pub fn roles(&self) -> &[Role] {
        &self.roles
    }
}
