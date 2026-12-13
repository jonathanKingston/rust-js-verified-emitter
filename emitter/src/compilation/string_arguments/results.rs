//! One borrowed str, a copied condition and an owned string success.
//! Validate the literal error exit, transfer, and both unwind tails.
use super::*;
use crate::scalar_core::readonly_host_leaf::copy_bool;
use core_ir::{
    BlockId, Edge, OptionPayload, ResultArm, ResultPayload, ResultType, UInt,
    result_packing::TextEntry,
};

const SHAPE: &str = "expected an exact conditional text Result";
const FROM: &str = "expected a checked String conversion loan";
const EXIT: &str = "expected exact text Result cleanup";

pub struct Results(pub(in crate::compilation) Vec<TextEntry>);

impl Results {
    pub(in crate::compilation) fn declarations(&self) -> String {
        self.0.iter().map(|e|format!(
            "export function {}(value: string, condition: boolean): {{ ok: string }} | {{ err: number }};\n",
            e.core().exports()[0].name)).collect()
    }
    pub fn emit(&self) -> Result<(String, String)> {
        let width = self.0.first().ok_or(SHAPE)?.core().profile();
        let names = self
            .0
            .iter()
            .map(|e| e.core().exports()[0].name.clone())
            .collect::<Vec<_>>();
        let module = backend_js::ClosedModule::new(width)
            .with_text_results(&self.0)
            .and_then(|m| m.finish(&names))
            .map_err(|e| e.to_string())?;
        Ok((module.source().into(), self.declarations()))
    }
}

pub fn compile_string_results(input: &[u8], spec: &[u8]) -> Result<Option<Results>> {
    let manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars) {
        return Ok(None);
    }
    let (source, profile) = checked_llbc(input, &manifest)?;
    let Some(decl) = l::result_schema::identify(&source)? else {
        return Ok(None);
    };
    let t = &source.translated;
    let root = |f: &l::Declaration| {
        f.item_meta.is_local
            && f.src == "Normal"
            && f.item_meta
                .name
                .last()
                .and_then(l::PathPart::ident)
                .is_some_and(|n| manifest.roots.iter().any(|r| r == n))
    };
    if !t.fun_decls.iter().flatten().any(|d| {
        root(d)
            && d.signature["inputs"][0]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["builtin"] == "Str"
            && d.signature["output"]["Untagged"]["Adt"]["id"] == decl.def_id
    }) {
        return Ok(None);
    }
    if t.fun_decls.iter().flatten().any(|d| d.item_meta.is_extern) {
        return Err(SHAPE.into());
    }
    let mut text = Intrinsics::identify(&source)?;
    let mut functions = vec![];
    for name in &manifest.roots {
        let mut matches = t.fun_decls.iter().flatten().filter(|f| {
            root(f) && f.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
        });
        let d = matches.next().ok_or(SHAPE)?;
        if matches.next().is_some()
            || !std::ptr::eq(nominals::function(&source, d.def_id)?, d)
            || !nominals::closed_local(d)
            || !d.item_meta.attr_info.public
            || !matches!(d.item_meta.name.as_slice(),[l::PathPart::Ident{ident:(krate,k)},l::PathPart::Ident{ident:(_,n)}] if krate==&t.crate_name && k==0 && n==0)
        {
            return Err(SHAPE.into());
        }
        functions.push(lower_root(&source, d, &mut text, decl.def_id)?);
    }
    let mut seen = BTreeSet::new();
    let mut entries = vec![];
    for e in manifest.exports {
        backend_js::validate_export_name(&e.name).map_err(|e| e.to_string())?;
        if !backend_js::is_binding_name(&e.name) || !seen.insert(e.name.clone()) {
            return Err(SHAPE.into());
        }
        entries.push(TextEntry::new(
            e.name,
            functions.get(e.function).ok_or(SHAPE)?.clone(),
            profile,
        )?);
    }
    if entries.is_empty() {
        return Err(SHAPE.into());
    }
    Ok(Some(Results(entries)))
}

fn lower_root(
    source: &l::Source,
    d: &l::Declaration,
    text: &mut Intrinsics,
    result: l::Id,
) -> Result<Function> {
    let b = &d.body["Structured"];
    let slots = b["locals"]["locals"].as_array().ok_or(SHAPE)?;
    if slots.len() != 6
        || b["locals"]["arg_count"] != 2
        || b["bound_body_regions"] != 13
        || d.body.as_object().is_none_or(|m| m.len() != 1)
        || serde_json::to_value(&d.generics).ok() != Some(nominals::binders(true))
    {
        return Err(SHAPE.into());
    }
    let str_id = slots[1]["ty"]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"]
        .as_u64()
        .ok_or(FROM)? as usize;
    text.standalone_text(source, str_id)?;
    let view = json!({"Untagged":{"Adt":{"id":str_id,"generics":args(json!([])),"builtin":"Str"}}});
    let reference = |region: Value| json!({"Untagged":{"Ref":[region,view,"Shared"]}});
    let body = |n: u32| reference(json!({"Body":n}));
    let boolean = json!({"Untagged":{"Scalar":"Bool"}});
    let string = &slots[4]["ty"];
    checked_string(source, text, string)?;
    let word = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
    let adt = json!({"id":result,"generics":{"regions":[],"types":[string,word],"const_generics":[],"trait_refs":[]},"builtin":null});
    let output = json!({"Untagged":{"Adt":adt}});
    let types = [&output, &body(4), &boolean, &boolean, string, &body(5)];
    if d.signature
        != nominals::signature(&[&reference(json!({"Var":{"Free":0}})), &boolean], &output)
        || !slots.iter().enumerate().all(|(i, s)| {
            s["index"] == i
                && &s["ty"] == types[i]
                && s["mutable"] == (i == 0 || i >= 3)
                && s["borrowck_constraints"] == json!([])
                && s.get("drop_flag_for") == Some(&Value::Null)
        })
    {
        return Err(SHAPE.into());
    }
    let local = |i: usize| slot(i, &slots[i]);
    let live = |i: usize| json!({"StorageLive":i});
    let dead = |i: usize| json!({"StorageDead":i});
    let aggregate = |variant: usize, operand: Value| json!({"Assign":[local(0),{"Aggregate":[{"Adt":[adt,variant,null]},[operand]]}]});
    let mut ids = optional::Ids::default();
    let steps = ids.kinds(&b["body"])?;
    let [
        _,
        _,
        _,
        select,
        _,
        _,
        copy,
        invoke,
        _,
        _,
        release,
        _,
        _,
        _,
        _,
        _,
    ] = steps.as_slice()
    else {
        return Err(SHAPE.into());
    };
    let arms = &select["Switch"]["branches"];
    let [yes, no] = arms.as_array().ok_or(SHAPE)?.as_slice() else {
        return Err(SHAPE.into());
    };
    let early = ids.kinds(no)?;
    if !ids.kinds(yes)?.is_empty() || early.len() != 5 {
        return Err(SHAPE.into());
    }
    let n=early[0]["Assign"][1]["Aggregate"][1][0]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1]
        .as_str().and_then(|s|s.parse::<u32>().ok()).ok_or(SHAPE)?;
    let literal = json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32",n.to_string()]}},"ty":word}}});
    if early.into_iter().ne([
        aggregate(1, literal),
        dead(3),
        dead(2),
        dead(1),
        json!("Return"),
    ]
    .iter())
    {
        return Err(SHAPE.into());
    }

    let witness = &copy["Assign"][1]["Use"][0]["Copy"][1];
    if !shared_str_copy(source, witness, &view, 13)
        || witness["Untagged"]["kind"]["TraitImpl"]["generics"]["regions"][0] != json!({"Body":8})
        || witness["Untagged"]["trait_decl_ref"]["generics"]["types"][0] != body(7)
    {
        return Err(FROM.into());
    }
    let call = &invoke["Call"];
    let callee = call["call"]["func"]["Regular"]["kind"]["Fun"]
        .as_u64()
        .ok_or(FROM)? as usize;
    nominals::function(source, callee)?;
    let checked: l::CallStatement = serde_json::from_value(call.clone()).map_err(|_| FROM)?;
    if !text.validate_from_str_call(&checked, true)? {
        return Err(FROM.into());
    }
    let glue = text.standard_destructor(source)?;
    let cleanup = &release["Drop"]["on_unwind"];
    for block in [&call["on_unwind"], cleanup] {
        if ids
            .kinds(block)?
            .into_iter()
            .ne([dead(2), dead(1), json!("UnwindResume")].iter())
        {
            return Err(EXIT.into());
        }
    }
    let expected = [
        live(0),
        live(3),
        json!({"Assign":[local(3),{"Use":[{"Copy":[local(2),copy_bool(source)?]},"Yes"]}]}),
        json!({"Switch":{"data":{"scrutinee":{"Value":{"Move":local(3)}},
            "branches":[[{"Untagged":{"kind":{"Bool":false},"ty":boolean}},1]],"fallback":0},"branches":arms}}),
        live(4),
        live(5),
        json!({"Assign":[local(5),{"Use":[{"Copy":[local(1),witness]},"Yes"]}]}),
        json!({"Call":{"call":{"func":{"Regular":{"kind":{"Fun":callee},"generics":args(json!([{"Body":1}]))}},
        "args":[{"Move":local(5)}],"safety":"Inherit"},"dest":local(4),"on_unwind":call["on_unwind"]}}),
        dead(5),
        aggregate(0, json!({"Move":local(4)})),
        json!({"Drop":{"place":local(4),"kind":"Conditional","fn_ptr":{"kind":{"Fun":glue},"generics":args(json!([{"Body":12}]))},"on_unwind":cleanup}}),
        dead(4),
        dead(3),
        dead(2),
        dead(1),
        json!("Return"),
    ];
    if steps.into_iter().ne(expected.iter()) {
        return Err(SHAPE.into());
    }
    Ok(producer(n))
}

fn producer(error: u32) -> Function {
    let layout = ResultType::new(
        ResultPayload::Value(OptionPayload::String),
        ResultPayload::Value(OptionPayload::UInt(UInt::U32)),
    );
    let v = ValueId;
    let arm = |index: usize, tag, parameters, op| Block {
        parameters,
        instructions: vec![
            Instruction {
                result: v(index),
                operation: op,
            },
            Instruction {
                result: v(index + 1),
                operation: Operation::Result {
                    layout,
                    arm: tag,
                    payload: v(index),
                },
            },
        ],
        terminator: Terminator::Return(v(index + 1)),
    };
    Function {
        parameters: vec![Type::Str, Type::Bool],
        result: Type::Result(layout),
        blocks: vec![
            Block {
                parameters: vec![(v(0), Type::Str), (v(1), Type::Bool)],
                instructions: vec![],
                terminator: Terminator::Branch {
                    condition: v(1),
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
            arm(
                3,
                ResultArm::Ok,
                vec![(v(2), Type::Str)],
                Operation::StringFromStr(v(2)),
            ),
            arm(
                5,
                ResultArm::Err,
                vec![],
                Operation::Literal(core_ir::Value::UInt {
                    ty: UInt::U32,
                    value: error.into(),
                }),
            ),
        ],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_ir::{self as c, FunctionId, Value as C};
    #[test]
    #[ignore = "requires the pinned conditional text Result fixture"]
    fn text_arms() {
        let source = std::fs::read(std::env::var_os("LLBC_STRING_RESULTS").unwrap()).unwrap();
        let spec=br#"{"roots":["copy_or_zero","copy_or_max"],"exports":[{"name":"copy_or_zero","function":0},{"name":"copy_or_max","function":1}],"boundary":"checked_rust_scalars"}"#;
        let entries = compile_string_results(&source, spec).unwrap().unwrap();
        assert_eq!(entries.0.len(), 2);
        for (entry, n) in entries.0.iter().zip([0, u32::MAX]) {
            let core = entry.core();
            assert_eq!(core.boundary(), Boundary::CheckedRustStrings);
            assert!(core.host_capabilities().is_empty());
            let Type::Result(layout) = core.functions()[0].ir().result else {
                panic!()
            };
            let raw = FunctionId(0);
            let functions = core.functions().iter().map(|f| f.ir().clone()).collect();
            let direct = c::CompilationUnit::validate_with_hosts(
                functions,
                vec![c::Export {
                    name: "raw".into(),
                    function: raw,
                }],
                core.boundary(),
                core.profile(),
                core.records().to_vec(),
                vec![],
                vec![],
            );
            assert!(matches!(
                direct,
                Err(c::UnitError::ResultExport(FunctionId(0)))
            ));
            let mut other = producer(n);
            other.parameters.reverse();
            assert!(TextEntry::new("other".into(), other, core.profile()).is_err());
            for s in ["", "a\0b", "é", "🎯"] {
                for ok in [true, false] {
                    let args = [C::Str(s.into()), C::Bool(ok)];
                    let (arm, payload) = if ok {
                        (ResultArm::Ok, C::String(s.into()))
                    } else {
                        (
                            ResultArm::Err,
                            C::UInt {
                                ty: UInt::U32,
                                value: n.into(),
                            },
                        )
                    };
                    assert_eq!(
                        core.execute(raw, &args, 32).unwrap(),
                        C::Result {
                            layout,
                            arm,
                            payload: payload.into()
                        }
                    );
                    let public = core.exports()[0].function;
                    assert!(core.execute(public, &args, 32).is_ok());
                    assert!(
                        core.execute(public, &[C::String(s.into()), C::Bool(ok)], 32)
                            .is_err()
                    );
                }
            }
        }
    }
}
