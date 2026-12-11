//! Source witness for readonly inherent methods forwarding scalar handle fields
//! and prepared value arguments to one approved primitive host call.
//! Caller-side loans, host effects and emission remain separate.
#![allow(dead_code)] // Consumed by opt-in storage admission.

use super::{CallSignature, RecordContext, Result, c, host_calls, l, promoted_str};
use serde_json::{Value, json};
use std::collections::BTreeMap;

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Leaf {
    pub(crate) receiver: l::Id,
    pub(crate) host: l::Id,
    pub(crate) arguments: Vec<Input>,
    /// Wrapper signature slot whose caller must supply a proven static string.
    /// The approved host still sees the ordinary readonly text argument.
    pub(crate) static_text_argument: Option<usize>,
    pub(crate) result: Output,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Input {
    ReceiverField(usize),
    /// Zero-based argument position in the method signature, including self.
    Argument(usize),
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Output {
    Unit,
    /// A closed one-field record built with the returned host u32.
    Record(l::Id),
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
enum Base {
    U32,
    Unit(l::Id),
    Str(l::Id),
    Record(l::Id),
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
enum Region {
    Free(u64),
    Body(u64),
    Static,
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
enum Type {
    Value(Base),
    Shared(Base, Region),
}

fn shape(ty: &l::Type) -> Result<Type> {
    if let l::Type::Ref(region, inner, l::Mutability::Shared) = ty {
        let Type::Value(base @ (Base::Record(_) | Base::Str(_))) = shape(inner.get())? else {
            return Err("readonly leaf reference target is unsupported".into());
        };
        let parsed = if let Some(index) = region["Body"].as_u64() {
            (region == &json!({"Body":index})).then_some(Region::Body(index))
        } else if let Some(index) = region["Var"]["Free"].as_u64() {
            (region == &json!({"Var":{"Free":index}})).then_some(Region::Free(index))
        } else if region == "Static" && matches!(base, Base::Str(_)) {
            Some(Region::Static)
        } else {
            None
        };
        return Ok(Type::Shared(
            base,
            parsed.ok_or("readonly leaf requires exact region identity")?,
        ));
    }
    let base = match ty {
        l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(width))) if width == "U32" => {
            Base::U32
        }
        l::Type::Adt(adt)
            if adt.generics.len() == 4
                && ["regions", "types", "const_generics", "trait_refs"]
                    .iter()
                    .all(|key| adt.generics.get(*key).is_some_and(Vec::is_empty)) =>
        {
            match adt.builtin.as_deref() {
                Some("Tuple") => Base::Unit(adt.id),
                Some("Str") => Base::Str(adt.id),
                None => Base::Record(adt.id),
                _ => return Err("readonly leaf type is unsupported".into()),
            }
        }
        _ => return Err("readonly leaf type is unsupported".into()),
    };
    Ok(Type::Value(base))
}

const U32: Type = Type::Value(Base::U32);

fn check_binders(decl: &l::Declaration, count: usize) -> Result<()> {
    if decl.generics.len() != 6
        || ![
            "types",
            "const_generics",
            "trait_clauses",
            "outlives",
            "trait_type_constraints",
        ]
        .iter()
        .all(|key| decl.generics.get(*key).is_some_and(Vec::is_empty))
        || decl.generics.get("regions").is_none_or(|regions| {
            regions.len() != count
                || regions.iter().enumerate().any(|(index, region)| {
                    *region
                        != json!({"index":index,"name":null,"variance":"Covariant",
                    "mutability":"Unknown","late_bound":true})
                })
        })
    {
        return Err("readonly leaf requires exact late-bound shared regions".into());
    }
    Ok(())
}

fn signature(decl: &l::Declaration) -> Result<l::Signature> {
    let signature: l::Signature = serde_json::from_value(decl.signature.clone())
        .map_err(|_| "malformed readonly leaf signature")?;
    if signature.is_unsafe != false
        || signature.abi != "Rust"
        || signature.is_variadic
        || decl
            .signature
            .as_object()
            .is_none_or(|fields| fields.len() != 5)
    {
        return Err("readonly leaf requires a safe nonvariadic Rust signature".into());
    }
    Ok(signature)
}

fn closed_scalar_product(source: &l::Source, nominal: l::Id) -> Result<usize> {
    let wrong = || "readonly leaf requires a closed u32-field product".to_owned();
    let mut matches = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|d| d.def_id == nominal);
    let decl = matches.next().ok_or_else(wrong)?;
    let fields = decl.kind["Struct"].as_array().ok_or_else(wrong)?;
    let field_type = raw_u32();
    if matches.next().is_some()
        || !decl.item_meta.is_local
        || decl.item_meta.is_extern
        || decl.src != "Normal"
        || decl.ptr_metadata != "None"
        || decl.kind.as_object().is_none_or(|kind| kind.len() != 1)
        || decl
            .generics
            .values()
            .any(|arguments| !arguments.is_empty())
        || fields.is_empty()
        || fields.iter().any(|field| field["ty"] != field_type)
    {
        return Err(wrong());
    }
    Ok(fields.len())
}

fn raw_u32() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}

pub(super) fn copy_u32(source: &l::Source) -> Result<Value> {
    let wrong = || "readonly leaf requires exact primitive u32 Copy provenance".to_owned();
    let mut traits = source
        .translated
        .trait_decls
        .iter()
        .flatten()
        .filter(|decl| {
            !decl.item_meta.is_local
                && !decl.item_meta.is_extern
                && decl.item_meta.lang_item.as_deref() == Some("Copy")
                && matches!(decl.item_meta.name.as_slice(), [a,b,c]
                if a.ident()==Some("core") && b.ident()==Some("marker") && c.ident()==Some("Copy"))
                && decl.details["src"] == "Normal"
                && decl.details["is_auto"] == false
                && decl.details["is_unsafe"] == false
        });
    let trait_id = traits.next().ok_or_else(wrong)?.def_id;
    let args =
        |types: Value| json!({"regions":[],"types":types,"const_generics":[],"trait_refs":[]});
    let self_args = json!({"id":trait_id,"generics":args(json!([raw_u32()]))});
    let implementations = source.translated.trait_impls.as_deref().ok_or_else(wrong)?;
    let mut matching = implementations
        .iter()
        .filter(|implementation| implementation["impl_trait"] == self_args);
    let implementation = matching.next().ok_or_else(wrong)?;
    let impl_id = implementation["def_id"].as_u64().ok_or_else(wrong)?;
    if traits.next().is_some()
        || matching.next().is_some()
        || implementations
            .iter()
            .filter(|d| d["def_id"] == impl_id)
            .count()
            != 1
        || implementation["item_meta"]["is_local"] != false
        || implementation["item_meta"]["is_extern"] != false
        || implementation["src"] != "Normal"
        || implementation["is_negative"] != false
        || implementation["is_unsafe"] != false
        || implementation["generics"]
            != json!({"regions":[],"types":[],"const_generics":[],
            "trait_clauses":[],"outlives":[],"trait_type_constraints":[]})
        || implementation["methods"] != json!([])
    {
        return Err(wrong());
    }
    Ok(
        json!({"Untagged":{"kind":{"TraitImpl":{"id":impl_id,"generics":args(json!([]))}},
        "trait_decl_ref":self_args}}),
    )
}

fn local(place: &l::Place) -> Option<l::Id> {
    match place.kind {
        l::PlaceKind::Local(id) => Some(id),
        _ => None,
    }
}

struct Locals {
    types: BTreeMap<l::Id, Type>,
    arguments: usize,
    region_count: u64,
}

impl Locals {
    fn check_place(&self, place: &l::Place, id: l::Id) -> Result<Type> {
        let ty = shape(place.ty.get())?;
        if local(place) != Some(id) || self.types.get(&id) != Some(&ty) {
            return Err("readonly leaf place identity/type mismatch".into());
        }
        Ok(ty)
    }

    fn type_for_argument(&self, id: l::Id) -> Option<Type> {
        self.types
            .get(&id)
            .copied()
            .filter(|_| (1..=self.arguments).contains(&id))
    }
}

fn prepared_input(
    locals: &Locals,
    receiver: l::Id,
    receiver_fields: usize,
    copy: &Value,
    temporary: Type,
    value: &l::Rvalue,
    raw: &Value,
) -> Result<Input> {
    let wrong =
        || "readonly leaf requires a field, value argument, or exact string reborrow".to_owned();
    match value {
        l::Rvalue::Use(l::Operand::Copy(place, _), flag)
            if temporary == U32 && shape(place.ty.get())? == U32 =>
        {
            if flag != "Yes" || raw["Use"][0]["Copy"][1] != *copy {
                return Err("readonly leaf requires exact primitive u32 Copy operand".into());
            }
            if let Some(id) = local(place) {
                if locals.type_for_argument(id) == Some(U32) {
                    return Ok(Input::Argument(id - 1));
                }
                return Err(wrong());
            }
            let l::PlaceKind::Projection(base, l::Projection::Field(None, field)) = &place.kind
            else {
                return Err(wrong());
            };
            let l::PlaceKind::Projection(root, l::Projection::Deref) = &base.kind else {
                return Err(wrong());
            };
            locals.check_place(root, 1)?;
            if shape(base.ty.get())? != Type::Value(Base::Record(receiver))
                || *field >= receiver_fields
            {
                return Err("readonly leaf receiver field identity/type mismatch".into());
            }
            Ok(Input::ReceiverField(*field))
        }
        l::Rvalue::Ref(borrow) => {
            let base = promoted_str::reborrow(borrow)?;
            let id = local(base).ok_or_else(wrong)?;
            let origin = locals.type_for_argument(id).ok_or_else(wrong)?;
            if locals.check_place(base, id)? != origin
                || !matches!((origin, temporary),
                    (Type::Shared(Base::Str(a), Region::Body(from)),
                    Type::Shared(Base::Str(b), Region::Body(to)))
                    if a == b && from != to)
                || raw["Ref"]["ptr_metadata"]["Read"]["kind"]["Projection"][0]["ty"]
                    != raw["Ref"]["place"]["kind"]["Projection"][0]["ty"]
            {
                return Err(
                    "readonly leaf string reborrow changes argument identity or region".into(),
                );
            }
            Ok(Input::Argument(id - 1))
        }
        _ => Err(wrong()),
    }
}

fn argument_tail(statements: &[l::Statement], count: usize, unwind: bool) -> bool {
    statements.len() == count + 1
        && statements.iter().take(count).zip((1..=count).rev()).all(|(statement, id)|
            matches!(statement.kind, l::StatementKind::StorageDead(found) if found == id))
        && matches!((&statements[count].kind, unwind),
            (l::StatementKind::UnwindResume, true) | (l::StatementKind::Return, false))
}

pub(crate) fn check(
    source: &l::Source,
    declaration: &l::Declaration,
    records: &RecordContext<'_>,
) -> Result<Leaf> {
    let wrong_body = || "readonly leaf requires its original straight-line host body".to_owned();
    let raw = declaration.body.get("Structured").ok_or_else(wrong_body)?;
    let body: l::StructuredBody = serde_json::from_value(raw.clone()).map_err(|_| wrong_body())?;
    let head = signature(declaration)?;
    let Some(receiver_ty) = head.inputs.first() else {
        return Err("readonly leaf requires its shared record receiver".into());
    };
    let Type::Shared(Base::Record(receiver), Region::Free(0)) = shape(receiver_ty.get())? else {
        return Err("readonly leaf requires its shared record receiver".into());
    };
    let receiver_fields = closed_scalar_product(source, receiver)?;
    let self_ty = &declaration.signature["inputs"][0]["Untagged"]["Ref"][1];
    if !declaration.item_meta.is_local
        || declaration.item_meta.is_extern
        || declaration.src != json!({"InherentImpl":{"self_ty":self_ty}})
        || !matches!(declaration.item_meta.name.iter().rev().collect::<Vec<_>>().as_slice(),
            [method, l::PathPart::Other(implementation), ..] if method.ident().is_some()
                && implementation == &json!({"Impl":{"Ty":{"params":{"regions":[],"types":[],
                    "const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]},
                    "skip_binder":self_ty,"kind":"InherentImplBlock"}}}))
    {
        return Err("readonly leaf requires the original inherent receiver declaration".into());
    }
    let region_count = raw["bound_body_regions"].as_u64().ok_or_else(wrong_body)?;
    let mut locals = Locals {
        types: BTreeMap::new(),
        arguments: body.locals.arg_count,
        region_count,
    };
    for local in &body.locals.locals {
        let ty = shape(local.ty.get())?;
        if matches!(ty, Type::Shared(_, region) if !matches!(region, Region::Body(id) if id < locals.region_count))
            || locals.types.insert(local.index, ty).is_some()
        {
            return Err("readonly leaf body local or region mismatch".into());
        }
    }
    let mut next_region = 0;
    let mut has_text = false;
    let mut static_text_argument = None;
    if head.inputs.len() != locals.arguments {
        return Err("readonly leaf argument inventory mismatch".into());
    }
    for (index, argument) in head.inputs.iter().enumerate() {
        let declared = shape(argument.get())?;
        let body_arg = locals.type_for_argument(index + 1);
        let matches = match (declared, body_arg) {
            (U32, Some(U32)) => true,
            (
                Type::Shared(base, Region::Free(region)),
                Some(Type::Shared(actual, Region::Body(_))),
            ) => {
                let ordered = region == next_region;
                next_region += 1;
                ordered && base == actual && (index == 0 || matches!(base, Base::Str(_)))
            }
            (
                Type::Shared(Base::Str(expected), Region::Static),
                Some(Type::Shared(Base::Str(actual), Region::Body(_))),
            ) if index > 0 && expected == actual => {
                static_text_argument = Some(index);
                true
            }
            _ => false,
        };
        if !matches {
            return Err("readonly leaf source argument or region mismatch".into());
        }
        if matches!(declared, Type::Shared(Base::Str(_), _))
            && std::mem::replace(&mut has_text, true)
        {
            return Err("readonly leaf allows at most one shared string argument".into());
        }
    }
    check_binders(declaration, next_region as usize)?;
    let result = shape(head.output.get())?;
    if locals.types.get(&0) != Some(&result) {
        return Err("readonly leaf return place type mismatch".into());
    }
    let result_witness = match result {
        Type::Value(Base::Unit(_)) => Output::Unit,
        Type::Value(Base::Record(id)) if closed_scalar_product(source, id)? == 1 => {
            Output::Record(id)
        }
        _ => return Err("readonly leaf requires unit or an owned one-field u32 result".into()),
    };

    let raw_statements = raw["body"]["statements"]
        .as_array()
        .ok_or_else(wrong_body)?;
    let statements = &body.body.statements;
    let [
        l::Statement {
            kind: l::StatementKind::StorageLive(0),
        },
        l::Statement {
            kind: l::StatementKind::StorageLive(host_out),
        },
        body_tail @ ..,
    ] = statements.as_slice()
    else {
        return Err(wrong_body());
    };
    let call_offset = body_tail
        .iter()
        .position(|statement| matches!(statement.kind, l::StatementKind::Call(_)))
        .ok_or_else(wrong_body)?;
    let (preparation, call_tail) = body_tail.split_at(call_offset);
    let [
        l::Statement {
            kind: l::StatementKind::Call(call),
        },
        after_call @ ..,
    ] = call_tail
    else {
        return Err(wrong_body());
    };
    let host = host_calls::target(call, records)?
        .ok_or("readonly leaf requires an approved host declaration")?;
    host_calls::check_regions(call, region_count)?;
    if !argument_tail(&call.on_unwind.statements, locals.arguments, true) {
        return Err(
            "readonly leaf host unwind must retire only the original arguments in order".into(),
        );
    }
    let mut hosts = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|decl| decl.def_id == host);
    let foreign = hosts
        .next()
        .ok_or("readonly leaf requires its original host declaration")?;
    if hosts.next().is_some()
        || !foreign.item_meta.is_local
        || !foreign.item_meta.is_extern
        || foreign.src != "Normal"
        || foreign.body["Extern"]["definition"] != "Unlinked"
        || !foreign.body["Extern"]["symbol"].is_string()
    {
        return Err("readonly leaf requires its original unlinked host declaration".into());
    }
    let host_signature = signature(foreign)?;
    check_binders(foreign, records.host_regions[&host])?;
    let host_result = shape(host_signature.output.get())?;
    if locals.check_place(&call.dest, *host_out)? != host_result
        || *host_out <= locals.arguments
        || preparation.len() != call.call.args.len() * 2
        || host_signature.inputs.len() != call.call.args.len()
    {
        return Err("readonly leaf host argument or result inventory mismatch".into());
    }

    let copy = copy_u32(source)?;
    let mut arguments = Vec::new();
    let mut temporaries = Vec::new();
    let mut host_region = 0;
    let (preparations, _) = preparation.as_chunks::<2>();
    for (index, (pair, operand)) in preparations.iter().zip(&call.call.args).enumerate() {
        let [
            l::Statement {
                kind: l::StatementKind::StorageLive(id),
            },
            l::Statement {
                kind: l::StatementKind::Assign(dest, value),
            },
        ] = pair
        else {
            return Err(wrong_body());
        };
        let l::Operand::Move(moved) = operand else {
            return Err("readonly leaf host argument must consume its own preparation".into());
        };
        let prepared = locals.check_place(dest, *id)?;
        if locals.check_place(moved, *id)? != prepared
            || *id <= locals.arguments
            || *id == *host_out
            || temporaries.contains(id)
        {
            return Err("readonly leaf host argument must consume its own preparation".into());
        }
        match (shape(host_signature.inputs[index].get())?, prepared) {
            (U32, U32) => {}
            (
                Type::Shared(Base::Str(a), Region::Free(region)),
                Type::Shared(Base::Str(b), Region::Body(_)),
            ) if a == b && region == host_region => {
                host_region += 1;
                host_calls::check_text_operand(operand, region_count)?;
            }
            _ => {
                return Err(
                    "readonly leaf call type disagrees with approved host declaration".into(),
                );
            }
        }
        let raw_value = &raw_statements[3 + index * 2]["kind"]["Assign"][1];
        arguments.push(prepared_input(
            &locals,
            receiver,
            receiver_fields,
            &copy,
            prepared,
            value,
            raw_value,
        )?);
        temporaries.push(*id);
    }
    if host_region as usize != records.host_regions[&host]
        || !arguments
            .iter()
            .any(|arg| matches!(arg, Input::ReceiverField(_)))
    {
        return Err(
            "readonly leaf requires its proved receiver field and host region inventory".into(),
        );
    }
    let (close, result_tail) = after_call
        .split_at_checked(temporaries.len())
        .ok_or_else(wrong_body)?;
    if !close.iter().zip(temporaries.iter().rev()).all(|(statement, id)|
        matches!(statement.kind, l::StatementKind::StorageDead(found) if found == *id)) {
        return Err("readonly leaf host argument scope escapes its call".into());
    }
    let tail = match (&result_witness, host_result, result_tail) {
        (
            Output::Unit,
            host_unit,
            [
                l::Statement {
                    kind: l::StatementKind::StorageDead(id),
                },
                l::Statement {
                    kind: l::StatementKind::Assign(dest, value),
                },
                tail @ ..,
            ],
        ) if *id == *host_out && host_unit == result => {
            check_result(&locals, dest, value, result, None)?;
            tail
        }
        (
            Output::Record(_),
            U32,
            [
                l::Statement {
                    kind: l::StatementKind::Assign(dest, value),
                },
                l::Statement {
                    kind: l::StatementKind::StorageDead(id),
                },
                tail @ ..,
            ],
        ) if *id == *host_out => {
            check_result(&locals, dest, value, result, Some(*host_out))?;
            tail
        }
        _ => return Err("readonly leaf result does not follow its host call".into()),
    };
    if !argument_tail(tail, locals.arguments, false) {
        return Err("readonly leaf result or argument scope escapes".into());
    }
    Ok(Leaf {
        receiver,
        host,
        arguments,
        static_text_argument,
        result: result_witness,
    })
}

fn check_result(
    locals: &Locals,
    dest: &l::Place,
    value: &l::Rvalue,
    result: Type,
    scalar: Option<l::Id>,
) -> Result<()> {
    let wrong = || "readonly leaf result must construct the declared owned host result".to_owned();
    let l::Rvalue::Aggregate(l::Aggregate::Adt(adt, None, None), fields) = value else {
        return Err(wrong());
    };
    let (nominal, builtin) = match result {
        Type::Value(Base::Unit(id)) => (id, Some("Tuple")),
        Type::Value(Base::Record(id)) => (id, None),
        _ => return Err(wrong()),
    };
    if locals.check_place(dest, 0)? != result
        || adt.id != nominal
        || adt.builtin.as_deref() != builtin
        || adt.generics.len() != 4
        || !["regions", "types", "const_generics", "trait_refs"]
            .iter()
            .all(|key| adt.generics.get(*key).is_some_and(Vec::is_empty))
    {
        return Err(wrong());
    }
    match (scalar, fields.as_slice()) {
        (None, []) => Ok(()),
        (Some(id), [l::Operand::Move(place)]) if locals.check_place(place, id)? == U32 => Ok(()),
        _ => Err(wrong()),
    }
}

pub(crate) fn lower(
    leaf: &Leaf,
    signature: &CallSignature,
    records: &RecordContext<'_>,
) -> Result<c::Function> {
    let receiver = *records
        .ids
        .get(&leaf.receiver)
        .ok_or("missing readonly leaf receiver layout")?;
    let Some(&c::Type::RecordRef {
        record,
        access: c::RecordAccess::ReadOnly,
    }) = signature.parameters.first()
    else {
        return Err("readonly leaf requires a readonly Core storage handle".into());
    };
    if record != receiver {
        return Err("readonly leaf requires the declared receiver layout".into());
    }
    let host = records
        .host_signatures
        .get(&leaf.host)
        .ok_or("missing readonly leaf host binding")?;
    let parameters = signature
        .parameters
        .iter()
        .copied()
        .enumerate()
        .map(|(index, ty)| (c::ValueId(index), ty))
        .collect::<Vec<_>>();
    let mut instructions = vec![];
    let mut next = parameters.len();
    let mut emit = |operation| {
        let result = c::ValueId(next);
        next += 1;
        instructions.push(c::Instruction { result, operation });
        result
    };
    let arguments = leaf
        .arguments
        .iter()
        .map(|input| match *input {
            Input::ReceiverField(field) => Ok(emit(c::Operation::RecordRead {
                record: c::ValueId(0),
                field,
            })),
            Input::Argument(position) => parameters
                .get(position)
                .map(|&(value, _)| value)
                .ok_or_else(|| "readonly leaf argument is not in the signature".into()),
        })
        .collect::<Result<Vec<_>>>()?;
    let value = emit(c::Operation::HostCall {
        capability: host.capability,
        arguments,
    });
    let result = match leaf.result {
        Output::Unit if signature.result == c::Type::Unit => value,
        Output::Record(id)
            if records.ids.get(&id).copied().map(c::Type::Record) == Some(signature.result) =>
        {
            let c::Type::Record(record) = signature.result else {
                return Err("readonly leaf requires the declared result layout".into());
            };
            emit(c::Operation::Record {
                record,
                fields: vec![value],
            })
        }
        _ => return Err("readonly leaf result does not match its signature".into()),
    };
    Ok(c::Function {
        parameters: signature.parameters.clone(),
        result: signature.result,
        blocks: vec![c::Block {
            parameters,
            instructions,
            terminator: c::Terminator::Return(result),
        }],
    })
}

#[cfg(test)]
mod tests;
