//! Reuse the loop test for the adjacent byte read and offset increment.
use super::*;

pub(super) struct LoopGuard {
    pub test: String,
    pub start: usize,
    pub byte_bound: Option<ByteBound>,
}

pub(super) struct ByteBound {
    offset: Id,
    slice: Id,
}

fn local(place: &Place) -> Option<Id> {
    match place.kind {
        PlaceKind::Local(id) => Some(id),
        _ => None,
    }
}

fn u32_to_usize(copy: &Place, offset: &Operand, cast: &Place, input: &Operand) -> Option<Id> {
    if !offset.ty().unsigned("U32")
        || !copy.ty.get().unsigned("U32")
        || !cast.ty.get().unsigned("Usize")
        || !operand_reads(input, local(copy)?)
    {
        return None;
    }
    match offset {
        Operand::Copy(place, _) | Operand::Move(place) => local(place),
        _ => None,
    }
}

fn reborrowed_slice(borrow: &Borrow) -> Option<Id> {
    let PlaceKind::Projection(base, Projection::Deref) = &borrow.place.kind else {
        return None;
    };
    if !matches!(borrow.kind, BorrowKind::Shared) || !base.ty.get().borrowed_bytes() {
        return None;
    }
    local(base)
}

// The ordinary guard recovery has already validated the core slice length
// call, the temporaries, and that the false arm exits this loop.
pub(super) fn byte_bound(prefix: &[(Id, &Statement)]) -> Option<ByteBound> {
    use StatementKind::{Assign, Call};
    let [(_, copy), (_, cast), (_, borrow), (_, len), (_, compare)] = prefix else {
        return None;
    };
    let Assign(copy, Rvalue::Use(offset, _)) = &copy.kind else {
        return None;
    };
    let Assign(cast, Rvalue::UnaryOp(UnaryOp::Cast(width), input)) = &cast.kind else {
        return None;
    };
    let Assign(receiver, Rvalue::Ref(borrow)) = &borrow.kind else {
        return None;
    };
    let Call(len) = &len.kind else {
        return None;
    };
    let Assign(_, Rvalue::BinaryOp(BinaryOp::Lt, left, right)) = &compare.kind else {
        return None;
    };
    let [argument] = len.call.args.as_slice() else {
        return None;
    };
    if !width.unsigned("Usize")
        || !operand_reads(argument, local(receiver)?)
        || !operand_reads(left, local(cast)?)
        || !operand_reads(right, local(&len.dest)?)
    {
        return None;
    }
    Some(ByteBound {
        offset: u32_to_usize(copy, offset, cast, input)?,
        slice: reborrowed_slice(borrow)?,
    })
}

impl FunctionEmitter<'_> {
    fn checked_byte_index(&self, index: &CallStatement, offset: Id, slice: Id) -> bool {
        let llbc::Function::Regular(reference) = &index.call.func;
        let FunctionKind::Fun(id) = reference.kind;
        self.module.functions.get(&id).is_some_and(|callee| {
            !callee.item_meta.is_local
                && matches!(callee.item_meta.name.as_slice(),
                    [root, owner, index, PathPart::Other(_), method]
                    if root.ident() == Some("core") && owner.ident() == Some("slice")
                        && index.ident() == Some("index") && method.ident() == Some("index"))
        }) && matches!(index.call.args.as_slice(), [at, receiver]
            if at.ty().unsigned("Usize") && receiver.ty().borrowed_bytes()
                && operand_reads(at, offset) && operand_reads(receiver, slice))
            && matches!(index.dest.ty.get(), Type::Ref(_, ty, Mutability::Shared) if ty.get().unsigned("U8"))
            && index.on_unwind.statements.iter().all(|stmt| {
                matches!(
                    stmt.kind,
                    StatementKind::StorageDead(_)
                        | StatementKind::UnwindResume
                        | StatementKind::UndefinedBehavior
                )
            })
    }

    // Only the leading statements may use the bound. An intervening index
    // change, slice change, control transfer, or call leaves normal lowering.
    pub(super) fn guarded_byte_prefix(
        &mut self,
        body: &[Statement],
        bound: ByteBound,
        depth: usize,
        lines: &mut Vec<String>,
    ) -> Result<usize> {
        use Rvalue::{BinaryOp as Binary, Ref, UnaryOp as Unary, Use};
        use StatementKind::{Assign, Call};
        let first: Vec<_> = body
            .iter()
            .enumerate()
            .filter(|(_, stmt)| !ignored(&stmt.kind))
            .map(|(index, stmt)| (index, &stmt.kind))
            .take(7)
            .collect();
        let [
            (_, Assign(copy, Use(offset, _))),
            (_, Assign(cast, Unary(UnaryOp::Cast(width), input))),
            (_, Assign(receiver, Ref(borrow))),
            (_, Call(index)),
            (_, Assign(byte, Use(Operand::Copy(read, _), _))),
            (
                _,
                Assign(increment, Binary(BinaryOp::Add(Overflow::Panic), old, Operand::Const(one))),
            ),
            (last, Assign(write, Use(next, _))),
        ] = first.as_slice()
        else {
            return Ok(0);
        };
        let (
            Some(copy_id),
            Some(cast_id),
            Some(receiver_id),
            Some(reference_id),
            Some(increment_id),
        ) = (
            local(copy),
            local(cast),
            local(receiver),
            local(&index.dest),
            local(increment),
        )
        else {
            return Ok(0);
        };
        let removed = [copy_id, cast_id, receiver_id, reference_id, increment_id];
        if u32_to_usize(copy, offset, cast, input) != Some(bound.offset)
            || !width.unsigned("Usize")
            || reborrowed_slice(borrow) != Some(bound.slice)
            || !self.checked_byte_index(index, cast_id, receiver_id)
            || local(byte).is_none()
            || !byte.ty.get().unsigned("U8")
            || !read.ty.get().unsigned("U8")
            || !matches!(&read.kind, PlaceKind::Projection(base, Projection::Deref)
                if local(base) == Some(reference_id) && matches!(base.ty.get(),
                    Type::Ref(_, ty, Mutability::Shared) if ty.get().unsigned("U8")))
            || !old.ty().unsigned("U32")
            || !operand_reads(old, bound.offset)
            || !one.get().ty.get().unsigned("U32")
            || !matches!(&one.get().kind, ConstantKind::Integer(IntegerConstant::Unsigned(width, value))
                if width == "U32" && value == "1")
            || !increment.ty.get().unsigned("U32")
            || !write.ty.get().unsigned("U32")
            || local(write) != Some(bound.offset)
            || !operand_reads(next, increment_id)
            || removed
                .iter()
                .any(|id| self.names.contains_key(id) || self.uses.get(id) != Some(&2))
            || removed.iter().copied().collect::<BTreeSet<_>>().len() != removed.len()
        {
            return Ok(0);
        }
        let indent = "  ".repeat(depth);
        let offset = self.place(write, true)?;
        let slice = self.local(bound.slice);
        lines.push(format!(
            "{indent}{} = {slice}[{offset}];",
            self.place(byte, true)?
        ));
        lines.push(format!("{indent}{offset} += 1;"));
        self.discarded.extend(removed);
        Ok(last + 1)
    }
}
