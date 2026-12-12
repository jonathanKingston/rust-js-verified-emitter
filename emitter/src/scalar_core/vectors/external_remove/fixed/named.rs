//! A fresh record of u32 fields followed by a Vec of host handles.
//! Consume every row including exceptional cleanup. The existing resolver
//! validates the cast, binder, item, Copy evidence, target and call chain.
use super::*;
use backend_js::named_callbacks::{Application, Handler, Layout, Registration};
use l::callback_routes::{Callbacks, Transfer};

const SHAPE: &str = "expected a fresh word record with one trailing handle vector";
const STEP: &str = "unsupported named callback registration or capture order";
const ACTION: &str = "expected a checked word update and optional event field write";

fn name(field: &Value) -> Result<String> {
    field["name"]
        .as_str()
        .filter(|s| !s.is_empty() && *s != "__proto__")
        .map(str::to_owned)
        .ok_or(SHAPE.into())
}
fn row(source: &l::Source, records: &RecordContext<'_>, ty: &Value) -> Result<String> {
    trivial(source, records, ty)?;
    let [field] = product(source, ty)?.1 else {
        return Err(SHAPE.into());
    };
    require(field["ty"] == unsigned("U32"), SHAPE)?;
    name(field)
}
fn word(value: &Value) -> Result<u32> {
    let digits = value["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1]
        .as_str()
        .ok_or(SHAPE)?;
    let n = digits.parse::<u32>().map_err(|_| SHAPE)?;
    require(
        *value
            == json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32",n.to_string()]}},"ty":unsigned("U32")}}}),
        SHAPE,
    )?;
    Ok(n)
}
fn field(base: Value, index: usize, ty: &Value) -> Value {
    same_path(base, json!({"Field":[null,index]}), ty)
}
fn slot(place: &Value, limit: usize) -> Result<usize> {
    id(&place["kind"]["Projection"][1]["Field"][1])
        .filter(|&i| i < limit)
        .ok_or(ACTION.into())
}
fn store(f: &mut Frame<'_>, src: Id, limit: usize) -> Result<usize> {
    let index = slot(&f.peek()?["Assign"][0], limit)?;
    let dest = field(f.deref(1)?, index, &unsigned("U32"));
    require(
        *f.next()? == json!({"Assign":[dest,{"Use":[f.moved(src)?,"Yes"]}]}),
        ACTION,
    )?;
    Ok(index)
}

struct Shape<'s, 'a> {
    source: &'s l::Source,
    records: &'a RecordContext<'s>,
    owner: &'s Value,
    vector: &'s Value,
    element: &'s Value,
    words: usize,
    copy: Value,
}
impl<'s> Shape<'s, '_> {
    fn handler(&self, target: Id, unit: &Value) -> Result<Handler> {
        let d = declaration(self.source, target)?;
        require(!d.item_meta.attr_info.public, ACTION)?;
        let mut inputs = vec![mutable(self.owner)];
        let event = d.signature["inputs"].get(1);
        if let Some(ty) = event {
            inputs.push(ty.clone());
        }
        let mut f = Frame::new(d, &inputs, unit, None)?;
        let sum = f.live()?;
        let ty = unsigned("U32");
        let expr = &f.peek()?["Assign"][1]["BinaryOp"];
        let index = slot(&expr[1]["Copy"][0], self.words)?;
        let place = field(f.deref(1)?, index, &ty);
        let increment = word(&expr[2])?;
        require(
            *f.ty(sum)? == ty
                && *f.next()?
                    == json!({"Assign":[f.place(sum)?,{"BinaryOp":[{"Add":"Panic"},{"Copy":[place,self.copy]},expr[2]]}]}),
            ACTION,
        )?;
        let counter = store(&mut f, sum, self.words)?;
        require(index == counter, ACTION)?;
        let event = if let Some(event) = event {
            let key = row(self.source, self.records, event)?;
            let temp = f.live()?;
            let read = field(f.place(2)?, 0, &ty);
            require(
                *f.ty(temp)? == ty
                    && *f.next()?
                        == json!({"Assign":[f.place(temp)?,{"Use":[{"Copy":[read,self.copy]},"Yes"]}]}),
                ACTION,
            )?;
            let dest = store(&mut f, temp, self.words)?;
            f.dead(&[temp])?;
            Some((key, dest))
        } else {
            None
        };
        f.unit(unit)?;
        f.dead(&[sum])?;
        if event.is_some() {
            f.dead(&[2])?;
        }
        f.dead(&[1])?;
        f.finish()?;
        Ok(Handler {
            counter,
            increment,
            event,
        })
    }

    fn accessor(&self, accessor: &'s l::Declaration) -> Result<()> {
        let ty = unsigned("U32");
        let mut f = Frame::new(accessor, &[shared(0, self.element)], &ty, None)?;
        let read = field(f.deref(1)?, 0, &ty);
        require(
            *f.next()? == json!({"Assign":[f.place(0)?,{"Use":[{"Copy":[read,self.copy]},"Yes"]}]}),
            "expected the declared handle projection",
        )?;
        f.dead(&[1])?;
        f.finish()
    }

    fn capture(&self, f: &mut Frame<'s>, owner: Value, unit: &Value) -> Result<Id> {
        let loan = f.live()?;
        f.borrow(
            loan,
            field(owner, self.words, self.vector),
            "TwoPhaseMut",
            unit,
        )?;
        Ok(loan)
    }
    fn append(&self, f: &mut Frame<'s>, effect: Id, loan: Id, value: Id) -> Result<()> {
        let allocator = self.records.vectors.global_allocator.ok_or(STEP)?;
        let alloc = json!({"Untagged":{"Adt":{"id":allocator,"generics":empty(),"builtin":null}}});
        require(f.ty(value)? == self.element, STEP)?;
        f.push(
            effect,
            &[f.moved(loan)?, f.moved(value)?],
            &[self.element, &alloc],
            self.records,
        )?;
        f.dead(&[value, loan, effect])
    }
    fn via_helper(
        &self,
        f: &mut Frame<'s>,
        state: Id,
        unit: &Value,
        cast: &Transfer,
        copy: &Transfer,
    ) -> Result<()> {
        let effect = f.live()?;
        let loan = f.live()?;
        let base = f.live()?;
        f.borrow(base, f.place(state)?, "Mut", unit)?;
        f.borrow(loan, f.deref(base)?, "TwoPhaseMut", unit)?;
        transfer(f, cast, effect, vec![f.moved(loan)?])?;
        f.dead(&[loan, base, effect])?;
        let helper = declaration(self.source, cast.callee)?;
        require(
            !helper.item_meta.attr_info.public
                && copy.caller == cast.callee
                && copy.input == Some(2),
            STEP,
        )?;
        let mut h = Frame::new(
            helper,
            &[mutable(self.owner), f.ty(cast.temporary)?.clone()],
            unit,
            None,
        )?;
        let handle = h.live()?;
        require(h.ty(handle)? == self.element, STEP)?;
        transfer(&mut h, copy, handle, vec![])?;
        h.mention(handle)?;
        let push = h.live()?;
        require(h.ty(push)? == unit, STEP)?;
        let base = h.deref(1)?;
        let captured = self.capture(&mut h, base, unit)?;
        let temp = h.live()?;
        require(
            *h.next()? == json!({"Assign":[h.place(temp)?,{"Use":[h.moved(handle)?,"Yes"]}]}),
            STEP,
        )?;
        self.append(&mut h, push, captured, temp)?;
        h.unit(unit)?;
        h.dead(&[handle, 2, 1])?;
        h.finish()
    }
}

// Match the exact original assignment identified by the resolver. No
// indirect calls, extra arguments or unconsumed lifetime rows are accepted.
fn transfer(f: &mut Frame<'_>, edge: &Transfer, dest: Id, mut args: Vec<Value>) -> Result<()> {
    let temp = f.live()?;
    require(
        temp == edge.temporary
            && f.position() == edge.assignment
            && edge.destination == dest
            && args.len() == edge.argument,
        STEP,
    )?;
    f.next()?;
    let regions = args.len();
    args.push(f.moved(temp)?);
    require(
        f.call(dest, &args, regions, &[], None)? == edge.callee,
        STEP,
    )?;
    f.dead(&[temp])
}

pub(crate) fn check(
    source: &l::Source,
    callbacks: &Callbacks,
    accessor: Id,
    hosts: &BTreeMap<Id, (String, String)>,
) -> Result<Application> {
    let root = declaration(source, callbacks.state_export)?;
    let records = RecordContext {
        vectors: crate::scalar_core::vectors::Intrinsics::identify(source)?,
        owned_text: crate::scalar_core::owned_text::Intrinsics::identify(source)?,
        option_drops: optional_drops::Intrinsics::identify(
            source,
            l::option_schema::identify(source)?,
        )?,
        ..Default::default()
    };
    let owner = &root.signature["output"];
    let (decl, fields) = product(source, owner)?;
    let (last, fields) = fields.split_last().ok_or(SHAPE)?;
    require(
        decl.def_id == callbacks.state_type
            && !fields.is_empty()
            && fields.len() <= 255
            && !callbacks.sites.is_empty()
            && callbacks.sites.len() <= 255,
        SHAPE,
    )?;
    let vector = &last["ty"];
    let element = &vector["Untagged"]["Adt"]["generics"]["types"][0];
    let typed: l::Untagged<l::Type> = serde_json::from_value(vector.clone()).map_err(|_| SHAPE)?;
    require(
        records.vectors.element_json(typed.get())? == Some(element),
        SHAPE,
    )?;
    let shape = Shape {
        source,
        records: &records,
        owner,
        vector,
        element,
        words: fields.len(),
        copy: readonly_host_leaf::copy_u32(source)?,
    };
    shape.accessor(declaration(source, accessor)?)?;
    let mut f = Frame::new(root, &[], owner, None)?;
    let state = f.live()?;
    let empty = f.live()?;
    let call: l::CallStatement =
        serde_json::from_value(f.peek()?["Call"].clone()).map_err(|_| SHAPE)?;
    require(
        f.ty(state)? == owner
            && f.ty(empty)? == vector
            && records.vectors.matches_new_call(&call)?,
        SHAPE,
    )?;
    f.call(empty, &[], 0, &[element], None)?;
    let args = f.peek()?["Assign"][1]["Aggregate"][1]
        .as_array()
        .ok_or(SHAPE)?;
    require(
        args.len() == fields.len() + 1
            && args.last() == Some(&f.moved(empty)?)
            && *f.next()?
                == json!({"Assign":[f.place(state)?,{"Aggregate":[{"Adt":[owner["Untagged"]["Adt"],null,null]},args]}]}),
        SHAPE,
    )?;
    let words = fields
        .iter()
        .zip(args)
        .map(|(field, value)| {
            require(field["ty"] == unsigned("U32"), SHAPE)?;
            Ok((name(field)?, word(value)?))
        })
        .collect::<Result<Vec<_>>>()?;
    let layout = Layout {
        words,
        handles: name(last)?,
        handle_field: row(source, &records, element)?,
    };
    f.drop_initial_vector(empty, &records)?;
    f.dead(&[empty])?;
    f.mention(state)?;
    f.own(source, &records, state)?;

    let mut handlers = BTreeMap::new();
    let mut registrations = vec![];
    let mut used = BTreeSet::new();
    for site in &callbacks.sites {
        let host = declaration(source, site.host)?;
        require(host.signature["output"] == *element, STEP)?;
        let cast = site.transfers.first().ok_or(STEP)?;
        require(
            cast.caller == root.def_id
                && cast.input.is_none()
                && site
                    .transfers
                    .last()
                    .is_some_and(|last| last.callee == site.host),
            STEP,
        )?;
        let unit = f.peek_live_type()?;
        require(canonical_unit(source, unit), STEP)?;
        let capture_before = match site.transfers.as_slice() {
            [direct] => {
                let effect = f.live()?;
                let owner = f.place(state)?;
                let loan = shape.capture(&mut f, owner, unit)?;
                let handle = f.live()?;
                transfer(&mut f, direct, handle, vec![])?;
                shape.append(&mut f, effect, loan, handle)?;
                true
            }
            [cast, copy] => {
                shape.via_helper(&mut f, state, unit, cast, copy)?;
                false
            }
            _ => return Err(STEP.into()),
        };
        let handler = shape.handler(site.target, unit)?;
        if let Some(previous) = handlers.insert(site.target, handler) {
            require(handlers.get(&site.target) == Some(&previous), STEP)?;
        }
        let (specifier, imported) = hosts.get(&site.host).ok_or(STEP)?;
        used.insert(site.host);
        registrations.push(Registration {
            target: site.target,
            specifier: specifier.clone(),
            imported: imported.clone(),
            capture_before,
        });
    }
    require(used.len() == hosts.len(), "unused named callback host")?;
    require(
        *f.next()? == json!({"Assign":[f.place(0)?,{"Use":[f.moved(state)?,"Yes"]}]}),
        SHAPE,
    )?;
    f.release_moved(state)?;
    f.dead(&[state])?;
    f.finish()?;
    Ok(Application {
        layout,
        handlers,
        registrations,
    })
}
