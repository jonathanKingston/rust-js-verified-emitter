//! The id-based shared Change loop, including the literal Remove wrapper.
use super::*;

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Change {
    pub(crate) function: l::Id,
    pub(crate) model: l::Id,
    pub(crate) task: l::Id,
    pub(crate) vector_field: usize,
    pub(crate) search: Search,
    pub(crate) equality: Site,
    pub(crate) found_branch: Site,
    pub(crate) choose_remove: Site,
    pub(crate) removal: Removal,
    pub(crate) toggle_index: Probe,
    pub(crate) toggle_read: Site,
    pub(crate) toggle_write_index: Probe,
    pub(crate) toggle_field: usize,
    pub(crate) toggle_write: Site,
    pub(crate) increment: Site,
    pub(crate) advance: Site,
    pub(crate) backedge: Site,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Wrapper {
    pub(crate) function: l::Id,
    pub(crate) change_call: Site,
    pub(crate) removes: bool,
}

pub(crate) fn change(source: &l::Source, target: l::Id) -> Result<Change> {
    let decl = declaration(source, target)?;
    let records = records(source)?;
    let proof = types(source, decl, &records, &[u32_ty(), bool_ty()])?;
    let context = &proof.context;
    let root = activity(proof.root)?;
    let [cursor, traversal, missing, end] = root.as_slice() else {
        return Err(REMOVAL.into());
    };
    let (index, initial) = assign(*cursor)?;
    require(
        u32_type(&index["ty"]) && constant(operand(initial, "Use")?, "0") && kind(*end) == "Return",
    )?;
    let cursor = local(index)?;
    init(*missing, &proof.output, &boolean(false))?;
    let u32_copy = readonly_host_leaf::copy_u32(source)?;
    let bool_copy = readonly_host_leaf::copy_bool(source)?;
    let loop_body = &kind(*traversal)["Loop"];
    let steps = activity(loop_body)?;
    let [
        prefix @ ..,
        read_id,
        copy_id,
        equals,
        found,
        add,
        advance,
        repeat,
    ] = steps.as_slice()
    else {
        return Err(REMOVAL.into());
    };
    require(prefix.len() == 10 && *kind(*repeat) == json!({"Continue":0}))?;
    let w = Traversal::check(context, prefix, index, &u32_copy)?;
    let id_field = observation_field(*read_id, w.row, &u32_ty(), &u32_copy)?;
    let (observed, _) = assign(*read_id)?;
    let (wanted, _) = assign(*copy_id)?;
    require(wanted["ty"] == u32_ty())?;
    init(
        *copy_id,
        wanted,
        &copied(&local_place(2, &u32_ty()), &u32_copy),
    )?;
    let (same, comparison) = assign(*equals)?;
    require(
        same["ty"] == bool_ty()
            && *comparison == json!({"BinaryOp":["Eq",as_move(observed),as_move(wanted)]}),
    )?;
    let (yes, no) = branches(*found, same)?;
    exact(no, &[])?;
    let yes_steps = activity(yes)?;
    let [copy_mode, choose, set_result, ret] = yes_steps.as_slice() else {
        return Err(REMOVAL.into());
    };
    let (mode, _) = assign(*copy_mode)?;
    require(mode["ty"] == bool_ty() && kind(*ret) == "Return")?;
    init(
        *copy_mode,
        mode,
        &copied(&local_place(3, &bool_ty()), &bool_copy),
    )?;
    init(*set_result, &proof.output, &boolean(true))?;
    let (delete, flip) = branches(*choose, mode)?;
    let delete_steps = activity(delete)?;
    let [reserve, cast_copy, cast, erase, drop] = delete_steps.as_slice() else {
        return Err(REMOVAL.into());
    };
    let scratch = increment(*add, *advance, index, &u32_copy)?;
    let removed = removal(
        &proof,
        &records,
        &w,
        [*reserve, *cast_copy, *cast, *erase, *drop],
        index,
        &u32_copy,
        scratch,
    )?;
    for step in w.calls() {
        quiet(step, scratch, proof.args)?
    }
    let toggled = check_toggle(
        &proof,
        &records,
        &w,
        flip,
        index,
        [&u32_copy, &bool_copy],
        scratch,
    )?;

    let [
        extent,
        guard_size,
        guard_copy,
        len,
        guard_loan,
        look,
        index_size,
        index_copy,
    ] = w.locals;
    let input = local(wanted)?;
    let observed_id = local(observed)?;
    let indexed = local(w.row)?;
    let predicate = local(same)?;
    let mode = local(mode)?;
    let arg = local(assign(*cast)?.0)?;
    let copied = local(assign(*cast_copy)?.0)?;
    let reserve_local = local(assign(*reserve)?.0)?;
    let mut seen = BTreeSet::new();
    require(
        [
            cursor,
            scratch,
            extent,
            guard_size,
            guard_copy,
            len,
            guard_loan,
            look,
            index_size,
            index_copy,
            input,
            observed_id,
            indexed,
            predicate,
            mode,
            arg,
            copied,
            reserve_local,
            removed,
        ]
        .into_iter()
        .chain(toggled.locals)
        .all(|slot| slot > proof.args && seen.insert(slot)),
    )?;
    let o = |row: Row<'_>| kind(row).clone();
    exact(
        proof.root,
        &[
            live(0),
            live(scratch),
            live(cursor),
            o(root[0]),
            fake(cursor, &u32_ty()),
            o(*traversal),
            dead(len),
            dead(guard_size),
            dead(extent),
            o(*missing),
            dead(cursor),
            dead(scratch),
            dead(3),
            dead(2),
            dead(1),
            o(*end),
        ],
    )?;
    let mut body = w.head()?;
    body.extend([
        live(predicate),
        live(observed_id),
        live(indexed),
        live(look),
        o(w.steps[6]),
        live(index_size),
        live(index_copy),
        o(w.steps[7]),
        o(w.steps[8]),
        dead(index_copy),
        o(w.steps[9]),
        dead(index_size),
        dead(look),
        o(*read_id),
        live(input),
        o(*copy_id),
        o(*equals),
        o(*found),
        dead(input),
        dead(indexed),
        dead(observed_id),
        dead(predicate),
        o(*add),
        o(*advance),
        dead(extent),
        o(*repeat),
    ]);
    exact(loop_body, &body)?;
    exact(
        yes,
        &[
            dead(input),
            dead(indexed),
            dead(observed_id),
            live(mode),
            o(*copy_mode),
            o(*choose),
            dead(mode),
            o(*set_result),
            dead(predicate),
            dead(extent),
            dead(cursor),
            dead(scratch),
            dead(3),
            dead(2),
            dead(1),
            o(*ret),
        ],
    )?;
    exact(
        delete,
        &[
            live(removed),
            live(reserve_local),
            o(*reserve),
            live(arg),
            live(copied),
            o(*cast_copy),
            o(*cast),
            dead(copied),
            o(*erase),
            dead(arg),
            dead(reserve_local),
            o(*drop),
            dead(removed),
        ],
    )?;

    Ok(Change {
        function: target,
        model: proof.model,
        task: nominal(&w.task)?,
        vector_field: w.field,
        search: w.search(*traversal, *read_id, id_field)?,
        equality: site(*equals)?,
        found_branch: site(*found)?,
        choose_remove: site(*choose)?,
        removal: removed_sites(*reserve, *erase, *drop)?,
        toggle_index: toggled.read_index,
        toggle_read: toggled.read,
        toggle_write_index: toggled.write_index,
        toggle_write: toggled.write,
        toggle_field: toggled.field,
        increment: site(*add)?,
        advance: site(*advance)?,
        backedge: site(*repeat)?,
    })
}

struct Toggle {
    read_index: Probe,
    read: Site,
    write_index: Probe,
    write: Site,
    field: usize,
    locals: [l::Id; 9],
}

fn check_toggle(
    proof: &Scope<'_>,
    records: &RecordContext<'_>,
    head: &Traversal<'_>,
    block: &Value,
    index: &Value,
    copies: [&Value; 2],
    scratch: l::Id,
) -> Result<Toggle> {
    let [u32_copy, bool_copy] = copies;
    let steps = activity(block)?;
    let [
        observe,
        read_copy,
        read_cast,
        read_index,
        read,
        writable,
        write_copy,
        write_cast,
        write_index,
        write,
    ] = steps.as_slice()
    else {
        return Err(REMOVAL.into());
    };
    let o = |row: Row<'_>| kind(row).clone();
    let cursor = local(index)?;
    let shared = lookup(
        proof,
        records,
        head,
        [*observe, *read_copy, *read_cast, *read_index],
        cursor,
        u32_copy,
        false,
    )?;
    let exclusive = lookup(
        proof,
        records,
        head,
        [*writable, *write_copy, *write_cast, *write_index],
        cursor,
        u32_copy,
        true,
    )?;
    quiet(*read_index, scratch, proof.args)?;
    quiet(*write_index, scratch, proof.args)?;
    let field = observation_field(*read, shared, &bool_ty(), bool_copy)?;
    let (flag, _) = assign(*read)?;
    let (dest, value) = assign(*write)?;
    require(
        dest["ty"] == bool_ty()
            && field_of(dest, local(exclusive)?)? == field
            && *value == json!({"UnaryOp":["Not",as_move(flag)]}),
    )?;
    let read_row = local(shared)?;
    let write_row = local(exclusive)?;
    let flag = local(flag)?;
    let r_vec = local(assign(*observe)?.0)?;
    let r_size = local(assign(*read_cast)?.0)?;
    let r_copy = local(assign(*read_copy)?.0)?;
    let w_vec = local(assign(*writable)?.0)?;
    let w_size = local(assign(*write_cast)?.0)?;
    let w_copy = local(assign(*write_copy)?.0)?;
    exact(
        block,
        &[
            live(flag),
            live(read_row),
            live(r_vec),
            o(*observe),
            live(r_size),
            live(r_copy),
            o(*read_copy),
            o(*read_cast),
            dead(r_copy),
            o(*read_index),
            dead(r_size),
            dead(r_vec),
            o(*read),
            live(write_row),
            live(w_vec),
            o(*writable),
            live(w_size),
            live(w_copy),
            o(*write_copy),
            o(*write_cast),
            dead(w_copy),
            o(*write_index),
            dead(w_size),
            dead(w_vec),
            o(*write),
            dead(flag),
            dead(write_row),
            dead(read_row),
        ],
    )?;
    Ok(Toggle {
        read_index: probe(*observe, *read_index)?,
        read: site(*read)?,
        write_index: probe(*writable, *write_index)?,
        write: site(*write)?,
        field,
        locals: [
            read_row, write_row, flag, r_vec, r_size, r_copy, w_vec, w_size, w_copy,
        ],
    })
}

fn lookup<'a>(
    proof: &Scope<'_>,
    records: &RecordContext<'_>,
    head: &Traversal<'_>,
    [borrow, copy, cast, call]: [Row<'a>; 4],
    cursor: l::Id,
    copy_witness: &Value,
    mutable: bool,
) -> Result<&'a Value> {
    let context = &proof.context;
    let access = if mutable { "Mut" } else { "Shared" };
    require(context.borrow(borrow, access)?["place"] == *head.place)?;
    let index = checked_cast(copy, cast, cursor, copy_witness)?;
    let result = context.method(call, &[assign(borrow)?.0, index])?;
    require(context.reference(&result["ty"], access)?.1 == &head.task)?;
    if mutable {
        super::super::set_all::index_mut::check(
            context.crate_,
            &records.vectors,
            call,
            &head.task,
        )?;
    } else {
        require(
            records
                .vectors
                .validate_wire_index(&super::super::call(call)?)?,
        )?;
    }
    Ok(result)
}

pub(crate) fn wrapper(
    source: &l::Source,
    target: l::Id,
    worker: &Change,
    removes: bool,
) -> Result<Wrapper> {
    let checked = checked_wrapper(source, target, worker)?;
    require(checked.removes == removes)?;
    Ok(checked)
}

/// A standalone public wrapper chooses its own source literal. Callers
/// assigning a specific role must additionally check it via `wrapper`.
pub(crate) fn checked_wrapper(
    source: &l::Source,
    target: l::Id,
    worker: &Change,
) -> Result<Wrapper> {
    let decl = declaration(source, target)?;
    require(target != worker.function)?;
    let records = records(source)?;
    let proof = types(source, decl, &records, &[u32_ty()])?;
    require(proof.model == worker.model)?;
    let work = activity(proof.root)?;
    let [borrow, copy, call, end] = work.as_slice() else {
        return Err(REMOVAL.into());
    };
    let context = &proof.context;
    let base = local_place(1, context.locals[&1]);
    let (_, model) = context.reference(context.locals[&1], "Mut")?;
    let local_borrow = assign(*borrow)?.0;
    let raw = context.borrow(*borrow, "TwoPhaseMut")?;
    require(
        raw["place"]["kind"] == json!({"Projection":[base,"Deref"]})
            && raw["place"]["ty"] == *model
            && kind(*end) == "Return",
    )?;
    let id_value = assign(*copy)?.0;
    require(u32_type(&id_value["ty"]))?;
    init(
        *copy,
        id_value,
        &copied(
            &local_place(2, &u32_ty()),
            &readonly_host_leaf::copy_u32(source)?,
        ),
    )?;
    let op = &kind(*call)["Call"];
    let target_id = id(&op["call"]["func"]["Regular"]["kind"]["Fun"])?;
    context.call_region(*call)?;
    let function = declaration(source, target_id)?;
    let _ = types(source, function, &records, &[u32_ty(), bool_ty()])?;
    let region = &op["call"]["func"]["Regular"]["generics"]["regions"];
    // This is only the selector. The complete operand, type, arity and
    // original callee are checked by the structural comparison below.
    let removes = op["call"]["args"][2]["Const"]["Untagged"]["kind"]["Bool"]
        .as_bool()
        .ok_or(REMOVAL)?;
    require(
        target_id == worker.function
            && op["dest"] == proof.output
            && op["call"]["safety"] == "Inherit"
            && op["call"]["args"]
                == json!([as_move(local_borrow), as_move(id_value), boolean(removes)])
            && op["call"]["func"]["Regular"]["generics"]
                == json!({
                    "regions":region,"types":[],"const_generics":[],"trait_refs":[]
                }),
    )?;
    exact(&op["on_unwind"], &[dead(2), dead(1), json!("UnwindResume")])?;
    let loan = local(local_borrow)?;
    let id_slot = local(id_value)?;
    require(loan > 2 && id_slot > 2 && loan != id_slot)?;
    exact(
        proof.root,
        &[
            live(0),
            live(loan),
            kind(*borrow).clone(),
            live(id_slot),
            kind(*copy).clone(),
            kind(*call).clone(),
            dead(id_slot),
            dead(loan),
            dead(2),
            dead(1),
            kind(*end).clone(),
        ],
    )?;
    Ok(Wrapper {
        function: target,
        change_call: site(*call)?,
        removes,
    })
}
