//! Pinned, non-generic inherent integer methods. Only reachable methods
//! must pass the witness. No local shim or name-only match is an intrinsic.
use super::{Env, Lower, RecordContext, Result, c, l, words};
use c::{Arithmetic, WordOp};
use serde_json::json;

const U32: c::Type = c::Type::UInt(c::UInt::U32);
#[derive(Clone, Copy)]
pub(crate) enum Method {
    Wrap(Arithmetic),
    Neg,
    Shift(WordOp),
    Checked(Arithmetic),
}

impl Method {
    fn result(self) -> c::Type {
        match self {
            Self::Checked(_) => c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
            _ => U32,
        }
    }

    fn name(name: &str) -> Option<Self> {
        Some(match name {
            "wrapping_add" => Self::Wrap(Arithmetic::Add),
            "wrapping_sub" => Self::Wrap(Arithmetic::Sub),
            "wrapping_mul" => Self::Wrap(Arithmetic::Mul),
            "wrapping_neg" => Self::Neg,
            "wrapping_shl" => Self::Shift(WordOp::Shl),
            "wrapping_shr" => Self::Shift(WordOp::Shr),
            "checked_add" => Self::Checked(Arithmetic::Add),
            "checked_sub" => Self::Checked(Arithmetic::Sub),
            "checked_mul" => Self::Checked(Arithmetic::Mul),
            "checked_div" => Self::Checked(Arithmetic::Div),
            "checked_rem" => Self::Checked(Arithmetic::Rem),
            _ => return None,
        })
    }
}

impl RecordContext<'_> {
    pub(crate) fn word_method(&self, call: &l::CallStatement) -> Result<Option<Method>> {
        let Some(source) = self.word_source else {
            return Ok(None);
        };
        let l::Function::Regular(target) = &call.call.func;
        let l::FunctionKind::Fun(id) = target.kind;
        let Some(d) = source.fun_decls.get(id).and_then(Option::as_ref) else {
            return Ok(None);
        };
        let meta = &d.item_meta;
        let [krate, module, l::PathPart::Other(binder), name] = meta.name.as_slice() else {
            return Ok(None);
        };
        if krate.ident() != Some("core") || module.ident() != Some("num") {
            return Ok(None);
        }
        let Some(method) = name.ident().and_then(Method::name) else {
            return Ok(None);
        };
        let ty = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
        if binder["Impl"]["Ty"]["skip_binder"] != ty {
            return Ok(None);
        }
        let params = json!({"regions":[],"types":[],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]});
        let args = json!({"regions":[],"types":[],"const_generics":[],"trait_refs":[]});
        let empty_impl =
            json!({"Impl":{"Ty":{"params":params,"skip_binder":ty,"kind":"InherentImplBlock"}}});
        let path =
            json!([{"Ident":["core",0]},{"Ident":["num",0]},empty_impl,{"Ident":[name.ident(),0]}]);
        let key = json!({"Fun":id});
        let mut names = source
            .item_names
            .as_array()
            .into_iter()
            .flatten()
            .filter(|entry| entry["key"] == key || entry["value"] == path);
        let canonical = |part: &l::PathPart| matches!(part,l::PathPart::Ident{ident:(_,n)} if n==0);
        if d.def_id != id
            || meta.is_local
            || meta.is_extern
            || !meta.attr_info.public
            || meta.opacity != "Foreign"
            || meta.lang_item.is_some()
            || !meta.diagnostic_item.is_null()
            || ![krate, module, name].into_iter().all(canonical)
            || *binder != empty_impl
            || json!(d.generics) != params
            || d.src != json!({"InherentImpl":{"self_ty":ty}})
            || d.body != "Opaque"
            || !names
                .next()
                .is_some_and(|entry| entry["key"] == key && entry["value"] == path)
            || names.next().is_some()
        {
            return Err("invalid inherent integer method identity".into());
        }
        let inputs = if matches!(method, Method::Neg) {
            vec![&ty]
        } else {
            vec![&ty, &ty]
        };
        let output = if matches!(method, Method::Checked(_)) {
            let option = self
                .option_declaration
                .ok_or("checked method requires standard Option")?;
            let mut generics = args.clone();
            generics["types"] = json!([ty]);
            json!({"Untagged":{"Adt":{"id":option.def_id,"generics":generics,"builtin":null}}})
        } else {
            ty.clone()
        };
        if d.signature
            != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":inputs,"output":output})
            || call.call.safety != "Inherit"
            || json!(target.generics) != args
            || call.call.args.len() != inputs.len()
            || call
                .call
                .args
                .iter()
                .any(|arg| super::ty(arg.ty()) != Ok(U32))
            || self.ty(call.dest.ty.get())? != method.result()
        {
            return Err("invalid inherent integer method signature or call".into());
        }
        super::cleanup_free_call(call)?;
        Ok(Some(method))
    }
}

impl Lower<'_> {
    pub(super) fn lower_word_method(
        &mut self,
        method: Method,
        call: &l::CallStatement,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        self.check_unwind_storage(call)?;
        if self.locate(&call.dest)?.2 != method.result() {
            return Err("integer method destination type mismatch".into());
        }
        let mut read = |arg| {
            let (v, ty) = self.operand(arg, env, out)?;
            if ty != U32 {
                return Err("integer method operand type mismatch".to_string());
            }
            Ok(v)
        };
        let first = read(&call.call.args[0])?;
        let wrap = |op, left, right| c::Operation::Binary {
            ty: c::UInt::U32,
            op,
            left,
            right,
            overflow: c::Overflow::Wrapping,
        };
        let op = if matches!(method, Method::Neg) {
            let zero = self.push(c::Operation::Literal(words::constant(0)), out);
            wrap(Arithmetic::Sub, zero, first)
        } else {
            let second = read(&call.call.args[1])?;
            match method {
                Method::Neg => unreachable!(),
                Method::Wrap(op) => wrap(op, first, second),
                Method::Checked(op) => c::Operation::CheckedU32 {
                    op,
                    left: first,
                    right: second,
                },
                Method::Shift(op) => {
                    let mask = self.push(c::Operation::Literal(words::constant(31)), out);
                    let right = self.push(
                        c::Operation::Word32 {
                            op: WordOp::And,
                            left: second,
                            right: mask,
                        },
                        out,
                    );
                    c::Operation::Word32 {
                        op,
                        left: first,
                        right,
                    }
                }
            }
        };
        Ok((self.push(op, out), method.result()))
    }
}
