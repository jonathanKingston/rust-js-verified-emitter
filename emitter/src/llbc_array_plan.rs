//! Checked structural plan consumed by the private local-array lowering module.
//! Checked plans consumed by the integrated private-array lowering path.
use crate::llbc as l;
use core_ir as c;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
type Result<T> = std::result::Result<T, String>;
fn require(ok: bool, message: &str) -> Result<()> {
    if ok {
        Ok(())
    } else {
        Err(format!("local arrays: {message}"))
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArrayShape {
    pub element: c::UInt,
    pub length: u32,
}
impl ArrayShape {
    pub fn core(self) -> c::Type {
        c::Type::Array {
            element: self.element,
            length: self.length.into(),
        }
    }
}
pub fn unsigned(ty: &l::Type) -> Result<c::UInt> {
    let l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(width))) = ty else {
        return Err("local arrays require UInt elements/indices".into());
    };
    match width.as_str() {
        "U8" => Ok(c::UInt::U8),
        "U32" => Ok(c::UInt::U32),
        "Usize" => Ok(c::UInt::Usize),
        _ => Err("unsupported local-array element width".into()),
    }
}
fn uint_json(ty: c::UInt) -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":match ty {c::UInt::U8=>"U8",c::UInt::U32=>"U32",c::UInt::Usize=>"Usize"}}}}})
}
fn usize_constant(n: u64) -> Value {
    json!({"Untagged":{"kind":{"Integer":{"Unsigned":["Usize",n.to_string()]}},"ty":uint_json(c::UInt::Usize)}})
}
fn length(value: &Value, profile: c::PointerWidth) -> Result<u32> {
    let constant: l::Untagged<l::Constant> = serde_json::from_value(value.clone())
        .map_err(|_| "array length requires a literal Usize constant")?;
    let constant = constant.get();
    require(
        unsigned(constant.ty.get())? == c::UInt::Usize,
        "length type is not usize",
    )?;
    let l::ConstantKind::Integer(l::IntegerConstant::Unsigned(width, text)) = &constant.kind else {
        return Err("array length is not an unsigned literal".into());
    };
    require(
        width == "Usize" && !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit()),
        "malformed length literal",
    )?;
    let n = text
        .parse::<u64>()
        .map_err(|_| "array length exceeds u64")?;
    require(
        profile == c::PointerWidth::Bits64 || n <= u64::from(u32::MAX),
        "length exceeds target usize",
    )?;
    u32::try_from(n).map_err(|_| "array length exceeds backend index bound".into())
}
pub fn shape(ty: &l::Type, profile: c::PointerWidth) -> Result<ArrayShape> {
    let l::Type::Array(element, n, tail) = ty else {
        return Err("expected a fixed array".into());
    };
    require(tail.is_null(), "unsupported array metadata")?;
    Ok(ArrayShape {
        element: unsigned(element.get())?,
        length: length(n, profile)?,
    })
}
fn local(place: &l::Place) -> Result<l::Id> {
    let l::PlaceKind::Local(id) = place.kind else {
        return Err("local arrays require unprojected locals".into());
    };
    Ok(id)
}
fn scalar_operand(
    operand: &l::Operand,
    locals: &BTreeMap<l::Id, &l::Type>,
    expected: c::UInt,
    profile: c::PointerWidth,
) -> Result<()> {
    match operand {
        l::Operand::Copy(place, _) | l::Operand::Move(place) => {
            let id = local(place)?;
            require(
                unsigned(place.ty.get())? == expected
                    && unsigned(locals.get(&id).ok_or("unknown array operand local")?)? == expected,
                "operand/local type mismatch",
            )
        }
        l::Operand::Const(value) => {
            require(
                unsigned(value.get().ty.get())? == expected,
                "constant operand type mismatch",
            )?;
            let l::ConstantKind::Integer(l::IntegerConstant::Unsigned(width, text)) =
                &value.get().kind
            else {
                return Err("array operands require unsigned constants".into());
            };
            require(
                !text.is_empty()
                    && text.bytes().all(|b| b.is_ascii_digit())
                    && width
                        == match expected {
                            c::UInt::U8 => "U8",
                            c::UInt::U32 => "U32",
                            c::UInt::Usize => "Usize",
                        },
                "malformed array operand",
            )?;
            let number = text
                .parse::<u64>()
                .map_err(|_| "array constant exceeds u64")?;
            let max = match (expected, profile) {
                (c::UInt::U8, _) => u8::MAX.into(),
                (c::UInt::U32, _) | (c::UInt::Usize, c::PointerWidth::Bits32) => u32::MAX.into(),
                _ => u64::MAX,
            };
            require(number <= max, "array constant exceeds source width")
        }
    }
}
#[derive(Clone, Debug)]
pub struct ReadSite {
    pub array: l::Id,
    pub borrow: l::Id,
    pub reference: l::Id,
    pub destination: l::Id,
    pub callee: l::Id,
    pub shape: ArrayShape,
}
#[derive(Debug)]
pub struct FunctionPlan {
    pub declaration: l::Id,
    pub arrays: BTreeMap<l::Id, ArrayShape>,
    pub ephemeral: BTreeSet<l::Id>,
    pub reads: BTreeMap<l::Id, ReadSite>,
}
impl FunctionPlan {
    pub fn is_index_call(&self, call: &l::CallStatement) -> bool {
        let Ok(dest) = local(&call.dest) else {
            return false;
        };
        let l::Function::Regular(reference) = &call.call.func;
        let l::FunctionKind::Fun(id) = reference.kind;
        self.reads.get(&dest).is_some_and(|site| site.callee == id)
    }
    pub fn owns_statement(&self, s: &l::Statement) -> bool {
        match &s.kind {
            l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => {
                self.ephemeral.contains(id)
            }
            l::StatementKind::Borrowck(l::Borrowck::FakeRead(p)) => {
                local(p).is_ok_and(|id| self.arrays.contains_key(&id))
            }
            l::StatementKind::Call(call) => self.is_index_call(call),
            l::StatementKind::Assign(p, _) => local(p).is_ok_and(|id| {
                self.arrays.contains_key(&id)
                    || self.ephemeral.contains(&id)
                    || deref_read_value(s).is_some_and(|reference| {
                        self.reads
                            .get(&reference)
                            .is_some_and(|site| site.destination == id)
                    })
            }),
            _ => false,
        }
    }
}
fn generic(types: Vec<Value>, consts: Vec<Value>, traits: Vec<Value>) -> Value {
    json!({"regions":[],"types":types,"const_generics":consts,"trait_refs":traits})
}
fn var(n: usize) -> Value {
    json!({"Untagged":{"TypeVar":{"Free":n}}})
}
fn const_var() -> Value {
    json!({"Untagged":{"kind":{"Var":{"Free":0}},"ty":uint_json(c::UInt::Usize)}})
}
fn array(element: Value, n: Value) -> Value {
    json!({"Untagged":{"Array":[element,n,null]}})
}
fn slice(element: Value) -> Value {
    json!({"Untagged":{"Slice":[element,null]}})
}
fn trait_ref(id: l::Id, types: Vec<Value>) -> Value {
    json!({"id":id,"generics":generic(types,vec![],vec![])})
}
fn ids(source: &l::Source, name: &[&str], lang: Option<&str>) -> Result<l::Id> {
    let found: Vec<_> = source
        .translated
        .trait_decls
        .iter()
        .flatten()
        .filter(|d| {
            !d.item_meta.is_local
                && !d.item_meta.is_extern
                && d.item_meta.lang_item.as_deref() == lang
                && d.item_meta
                    .name
                    .iter()
                    .map(l::PathPart::ident)
                    .eq(name.iter().copied().map(Some))
        })
        .collect();
    require(
        found.len() == 1,
        "standard trait identity must resolve uniquely",
    )?;
    require(
        source
            .translated
            .trait_decls
            .iter()
            .flatten()
            .filter(|d| d.def_id == found[0].def_id)
            .count()
            == 1,
        "duplicate trait identity",
    )?;
    Ok(found[0].def_id)
}
fn implementation<'a>(
    source: &'a l::Source,
    id: l::Id,
    path: &[&str],
    expected: Value,
    unsafe_impl: bool,
) -> Result<&'a Value> {
    let found: Vec<_> = source
        .translated
        .trait_impls
        .as_deref()
        .ok_or("array index requires implementation metadata")?
        .iter()
        .filter(|x| x["def_id"].as_u64() == Some(id as u64))
        .collect();
    require(
        found.len() == 1,
        "trait implementation identity must resolve uniquely",
    )?;
    let imp = found[0];
    let names: Vec<_> = imp["item_meta"]["name"]
        .as_array()
        .ok_or("implementation path missing")?
        .iter()
        .filter_map(|v| v["Ident"][0].as_str())
        .collect();
    require(
        names == path
            && imp["item_meta"]["is_local"] == false
            && imp["item_meta"]["is_extern"] == false
            && imp["src"] == "Normal"
            && imp["is_negative"] == false
            && imp["is_unsafe"] == unsafe_impl
            && imp["impl_trait"] == expected,
        "nonstandard/mismatched index implementation",
    )?;
    Ok(imp)
}
fn witness(value: &Value) -> Result<(&Value, l::Id)> {
    require(
        value["regions"] == json!([]) && value["outlives"] == json!([]),
        "unsupported witness binder",
    )?;
    let inner = &value["skip_binder"]["Untagged"];
    let id = inner["kind"]["TraitImpl"]["id"]
        .as_u64()
        .and_then(|n| n.try_into().ok())
        .ok_or("expected concrete implementation witness")?;
    Ok((inner, id))
}
fn clause(id: l::Id, types: Vec<Value>) -> Value {
    json!({"regions":[],"outlives":[],"skip_binder":{"id":id,"generics":generic(types,vec![],vec![])}})
}
fn clause_witness(id: l::Id, types: Vec<Value>) -> Value {
    json!({"regions":[],"outlives":[],"skip_binder":{"Untagged":{"kind":{"Clause":[{"Free":0},{"regions":[]}]},"trait_decl_ref":trait_ref(id,types)}}})
}
fn params(
    value: &Value,
    regions: usize,
    types: usize,
    consts: usize,
    expected_clause: Option<Value>,
) -> Result<()> {
    let object = value
        .as_object()
        .ok_or("missing generic parameter metadata")?;
    require(
        object.len() == 6
            && object.keys().all(|key| {
                matches!(
                    key.as_str(),
                    "regions"
                        | "types"
                        | "const_generics"
                        | "trait_clauses"
                        | "outlives"
                        | "trait_type_constraints"
                )
            }),
        "unsupported generic parameter fields",
    )?;
    for (name, count) in [
        ("regions", regions),
        ("types", types),
        ("const_generics", consts),
    ] {
        let entries = value[name]
            .as_array()
            .ok_or("missing generic parameter list")?;
        require(
            entries.len() == count
                && entries
                    .iter()
                    .enumerate()
                    .all(|(n, v)| v["index"].as_u64() == Some(n as u64)),
            "generic parameter indices/count mismatch",
        )?;
    }
    require(
        value["const_generics"]
            .as_array()
            .unwrap()
            .iter()
            .all(|v| v["ty"] == uint_json(c::UInt::Usize))
            && value["trait_type_constraints"] == json!([]),
        "unsupported const/type constraint",
    )?;
    let clauses = value["trait_clauses"]
        .as_array()
        .ok_or("missing trait clauses")?;
    match expected_clause {
        None => require(clauses.is_empty(), "unexpected trait clauses"),
        Some(expected) => require(
            clauses.len() == 1
                && clauses[0]["clause_id"] == 0
                && clauses[0]["origin"] == "WhereClauseOnImpl"
                && clauses[0]["trait_"] == expected,
            "generic trait clause mismatch",
        ),
    }
}
/// Recognize precisely the retained standard array -> slice Index<usize> graph.
/// The pinned standard implementation is a builtin trust boundary, not an
/// arbitrary external-call or UB-unwind admission rule.
fn index_callee(source: &l::Source, call: &l::CallStatement, shape: ArrayShape) -> Result<l::Id> {
    let l::Function::Regular(reference) = &call.call.func;
    let l::FunctionKind::Fun(id) = reference.kind;
    let found: Vec<_> = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|d| d.def_id == id)
        .collect();
    require(found.len() == 1, "index callee must resolve uniquely")?;
    let decl = found[0];
    let names: Vec<_> = decl
        .item_meta
        .name
        .iter()
        .filter_map(l::PathPart::ident)
        .collect();
    require(
        names == ["core", "array", "index"]
            && !decl.item_meta.is_local
            && !decl.item_meta.is_extern
            && decl.body == "Opaque",
        "expected opaque standard array index",
    )?;
    let index_trait = ids(source, &["core", "ops", "index", "Index"], Some("Index"))?;
    let slice_trait = ids(source, &["core", "slice", "index", "SliceIndex"], None)?;
    let element = uint_json(shape.element);
    let usize_ty = uint_json(c::UInt::Usize);
    let g = &reference.generics;
    require(
        g.len() == 4
            && g.get("regions") == Some(&vec![json!("Erased")])
            && g.get("types") == Some(&vec![element.clone(), usize_ty.clone(), element.clone()])
            && g.get("const_generics") == Some(&vec![usize_constant(shape.length.into())]),
        "index substitutions mismatch",
    )?;
    let traits = g.get("trait_refs").ok_or("missing index trait witness")?;
    require(traits.len() == 1, "unexpected index trait witnesses")?;
    let (slice_index, slice_impl) = witness(&traits[0])?;
    require(
        slice_index["trait_decl_ref"]
            == trait_ref(
                index_trait,
                vec![slice(element.clone()), usize_ty.clone(), element.clone()],
            ),
        "slice Index witness mismatch",
    )?;
    let sg = &slice_index["kind"]["TraitImpl"]["generics"];
    let sw = sg["trait_refs"]
        .as_array()
        .ok_or("missing SliceIndex witness")?;
    require(sw.len() == 1, "unexpected SliceIndex witnesses")?;
    let (usize_index, usize_impl) = witness(&sw[0])?;
    require(
        usize_index["trait_decl_ref"]
            == trait_ref(
                slice_trait,
                vec![usize_ty.clone(), slice(element.clone()), element.clone()],
            )
            && usize_index["kind"]["TraitImpl"]["generics"]
                == generic(vec![element.clone()], vec![], vec![]),
        "usize SliceIndex witness mismatch",
    )?;
    require(
        *sg == generic(vec![element.clone(), usize_ty, element], vec![], sw.clone()),
        "slice index substitutions mismatch",
    )?;
    let slice_definition = implementation(
        source,
        slice_impl,
        &["core", "slice", "index"],
        trait_ref(index_trait, vec![slice(var(0)), var(1), var(2)]),
        false,
    )?;
    let usize_definition = implementation(
        source,
        usize_impl,
        &["core", "slice", "index"],
        trait_ref(
            slice_trait,
            vec![uint_json(c::UInt::Usize), slice(var(0)), var(0)],
        ),
        true,
    )?;
    params(
        &slice_definition["generics"],
        0,
        3,
        0,
        Some(clause(slice_trait, vec![var(1), slice(var(0)), var(2)])),
    )?;
    params(&usize_definition["generics"], 0, 1, 0, None)?;
    require(
        slice_definition["generics"]["outlives"] == json!([])
            && usize_definition["generics"]["outlives"] == json!([]),
        "unsupported implementation lifetime constraints",
    )?;
    let src = &decl.src["TraitImpl"];
    require(
        src["reuses_default"] == false && src["item_id"] == 0,
        "index source must name its own standard method",
    )?;
    let impl_id = src["impl_ref"]["id"]
        .as_u64()
        .and_then(|n| n.try_into().ok())
        .ok_or("missing array implementation identity")?;
    let expected = trait_ref(
        index_trait,
        vec![array(var(0), const_var()), var(1), var(2)],
    );
    let imp = implementation(source, impl_id, &["core", "array"], expected.clone(), false)?;
    require(
        src["trait_ref"] == expected
            && imp["methods"][0]["skip_binder"]["id"].as_u64() == Some(id as u64),
        "method/implementation link mismatch",
    )?;
    params(
        &imp["generics"],
        0,
        3,
        1,
        Some(clause(index_trait, vec![slice(var(0)), var(1), var(2)])),
    )?;
    require(
        imp["generics"]["outlives"] == json!([]),
        "unsupported array implementation lifetime constraints",
    )?;
    let decl_params = serde_json::to_value(&decl.generics).map_err(|e| e.to_string())?;
    params(
        &decl_params,
        1,
        3,
        1,
        Some(clause(index_trait, vec![slice(var(0)), var(1), var(2)])),
    )?;
    let mut method_generics = generic(
        vec![var(0), var(1), var(2)],
        vec![const_var()],
        vec![clause_witness(
            index_trait,
            vec![slice(var(0)), var(1), var(2)],
        )],
    );
    require(
        src["impl_ref"]["generics"] == method_generics,
        "array implementation substitution mismatch",
    )?;
    method_generics["regions"] = json!([{"Var":{"Bound":[0,0]}}]);
    require(
        imp["methods"].as_array().is_some_and(|v| v.len() == 1)
            && imp["methods"][0]["skip_binder"]["generics"] == method_generics
            && imp["methods"][0]["kind"] == json!({"TraitMethod":[index_trait,0]}),
        "array method binder mismatch",
    )?;
    params(&imp["methods"][0]["params"], 1, 0, 0, None)?;
    let sig = json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":[{"Untagged":{"Ref":[{"Var":{"Free":0}},array(var(0),const_var()),"Shared"]}},var(1)],"output":{"Untagged":{"Ref":[{"Var":{"Free":0}},var(2),"Shared"]}}});
    require(decl.signature == sig, "standard index signature mismatch")?;
    require(
        matches!(
            call.on_unwind.statements.as_slice(),
            [l::Statement {
                kind: l::StatementKind::UndefinedBehavior
            }]
        ),
        "index requires exact inert UB unwind placeholder",
    )?;
    Ok(id)
}
fn ref_shape(ty: &l::Type, profile: c::PointerWidth) -> Result<Option<ArrayShape>> {
    match ty {
        l::Type::Ref(_, inner, l::Mutability::Shared) => match inner.get() {
            l::Type::Array(..) => Ok(Some(shape(inner.get(), profile)?)),
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}
fn pointer_metadata(v: &Value) -> Result<()> {
    let c = &v["Const"]["Untagged"];
    let adt = &c["ty"]["Untagged"]["Adt"];
    let generics = adt["generics"]
        .as_object()
        .ok_or("borrow pointer metadata requires empty tuple")?;
    require(
        v.as_object().is_some_and(|m| m.len() == 1)
            && c["kind"] == json!({"Adt":[null,[]]})
            && adt["builtin"] == "Tuple"
            && generics
                .values()
                .all(|x| x.as_array().is_some_and(Vec::is_empty)),
        "borrow pointer metadata is not an empty tuple",
    )
}
fn plain_place(place: &l::Place) -> Result<()> {
    require(
        !matches!(
            place.ty.get(),
            l::Type::Array(..) | l::Type::Ref(..) | l::Type::Slice(..)
        ),
        "array/reference escape or unsupported use",
    )?;
    if let l::PlaceKind::Projection(base, _) = &place.kind {
        plain_place(base)?;
    }
    Ok(())
}
fn plain_operand(value: &l::Operand) -> Result<()> {
    match value {
        l::Operand::Copy(p, _) | l::Operand::Move(p) => plain_place(p),
        l::Operand::Const(c) => require(
            !matches!(
                c.get().ty.get(),
                l::Type::Array(..) | l::Type::Ref(..) | l::Type::Slice(..)
            ),
            "aggregate/reference constant",
        ),
    }
}
fn plain_rvalue(value: &l::Rvalue) -> Result<()> {
    match value {
        l::Rvalue::Use(o, _) | l::Rvalue::UnaryOp(_, o) => plain_operand(o),
        l::Rvalue::BinaryOp(_, a, b) => {
            plain_operand(a)?;
            plain_operand(b)
        }
        l::Rvalue::Aggregate(_, values) => values.iter().try_for_each(plain_operand),
        l::Rvalue::Discriminant(p) => plain_place(p),
        l::Rvalue::Ref(_) => {
            Err("mixed record storage/array or escaping borrow is not admitted".into())
        }
    }
}
fn scalar_reference(ty: &l::Type) -> Result<(&Value, c::UInt)> {
    let l::Type::Ref(region, inner, l::Mutability::Shared) = ty else {
        return Err("expected a shared scalar read reference".into());
    };
    Ok((region, unsigned(inner.get())?))
}
fn deref_read_value(statement: &l::Statement) -> Option<l::Id> {
    let l::StatementKind::Assign(_, l::Rvalue::Use(l::Operand::Copy(place, _), _)) =
        &statement.kind
    else {
        return None;
    };
    let l::PlaceKind::Projection(base, l::Projection::Deref) = &place.kind else {
        return None;
    };
    local(base).ok()
}
fn aggregate_shape(aggregate: &l::Aggregate, profile: c::PointerWidth) -> Result<ArrayShape> {
    let l::Aggregate::Array(element, n, tail) = aggregate else {
        return Err("expected a literal array aggregate".into());
    };
    require(tail.is_null(), "unsupported aggregate metadata")?;
    Ok(ArrayShape {
        element: unsigned(element.get())?,
        length: length(n, profile)?,
    })
}
#[derive(Debug)]
enum Pending {
    Borrow {
        array: l::Id,
        borrow: l::Id,
        shape: ArrayShape,
    },
    Read(ReadSite),
}
/// No initializedness facts escape this structural pass. Actual SSA reads,
/// scalar literal ranges and assignment admission remain in normal lowering.
pub fn function_plan(
    source: &l::Source,
    decl: &l::Declaration,
    profile: c::PointerWidth,
) -> Result<Option<FunctionPlan>> {
    let l::Body::Structured(body) =
        serde_json::from_value(decl.body.clone()).map_err(|e| format!("array body decode: {e}"))?
    else {
        return Ok(None);
    };
    if !body.locals.locals.iter().any(|local|matches!(local.ty.get(),l::Type::Array(..))||matches!(local.ty.get(),l::Type::Ref(_,inner,_) if matches!(inner.get(),l::Type::Array(..)))) {return Ok(None)}
    require(
        decl.generics.values().all(Vec::is_empty),
        "array-bearing functions must be nongeneric",
    )?;
    require(
        decl.signature["is_unsafe"] == false
            && decl.signature["abi"] == "Rust"
            && decl.signature["is_variadic"] == false,
        "array-bearing functions require safe nonvariadic Rust ABI",
    )?;
    let signature: l::Signature =
        serde_json::from_value(decl.signature.clone()).map_err(|e| e.to_string())?;
    require(
        signature
            .inputs
            .iter()
            .chain(std::iter::once(&signature.output))
            .all(|t| {
                !matches!(
                    t.get(),
                    l::Type::Array(..) | l::Type::Ref(..) | l::Type::Slice(..)
                )
            }),
        "no array/ref/slice signature ABI",
    )?;
    let mut locals = BTreeMap::new();
    let mut arrays = BTreeMap::new();
    let mut array_refs = BTreeMap::new();
    let mut scalar_refs = BTreeMap::new();
    for local in &body.locals.locals {
        require(
            locals.insert(local.index, local.ty.get()).is_none(),
            "duplicate local identity",
        )?;
        match local.ty.get() {
            l::Type::Array(..) => {
                arrays.insert(local.index, shape(local.ty.get(), profile)?);
            }
            l::Type::Ref(..) => {
                if let Some(shape) = ref_shape(local.ty.get(), profile)? {
                    array_refs.insert(local.index, shape);
                } else {
                    scalar_refs.insert(local.index, scalar_reference(local.ty.get())?);
                }
            }
            l::Type::Slice(..) => return Err("local arrays do not admit slice locals".into()),
            _ => {}
        }
    }
    let ephemeral = array_refs
        .keys()
        .chain(scalar_refs.keys())
        .copied()
        .collect();
    let mut plan = FunctionPlan {
        declaration: decl.def_id,
        arrays,
        ephemeral,
        reads: BTreeMap::new(),
    };
    let mut defined = BTreeSet::new();
    let mut borrowed = BTreeSet::new();
    let mut read_refs = BTreeSet::new();
    let mut pending = None;
    for statement in &body.body.statements {
        if let l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) =
            statement.kind
        {
            require(locals.contains_key(&id), "unknown storage local")?;
            match &pending {
                Some(Pending::Borrow { array, borrow, .. }) => require(
                    id != *array && id != *borrow,
                    "loan invalidated before index call",
                )?,
                Some(Pending::Read(site)) => require(
                    id != site.array && id != site.reference,
                    "read reference invalidated before copy",
                )?,
                None => {}
            }
            continue;
        }
        if matches!(&pending, Some(Pending::Read(_))) {
            let Some(Pending::Read(mut site)) = pending.take() else {
                unreachable!()
            };
            let l::StatementKind::Assign(dest, l::Rvalue::Use(l::Operand::Copy(place, _), _)) =
                &statement.kind
            else {
                return Err("index result requires immediate dereference copy".into());
            };
            let l::PlaceKind::Projection(base, l::Projection::Deref) = &place.kind else {
                return Err("index result must be dereferenced once".into());
            };
            require(
                local(base)? == site.reference
                    && scalar_reference(base.ty.get())?
                        == scalar_reference(locals[&site.reference])?
                    && unsigned(place.ty.get())? == site.shape.element,
                "mistyped index dereference",
            )?;
            site.destination = local(dest)?;
            require(
                unsigned(dest.ty.get())? == site.shape.element
                    && unsigned(
                        locals
                            .get(&site.destination)
                            .ok_or("unknown dereference destination")?,
                    )? == site.shape.element,
                "mistyped dereference destination",
            )?;
            require(
                plan.reads.insert(site.reference, site).is_none(),
                "duplicate scalar read loan",
            )?;
            continue;
        }
        // Only storage markers may intervene between the borrow and its call.
        if let Some(Pending::Borrow {
            array,
            borrow,
            shape,
        }) = pending.take()
        {
            let l::StatementKind::Call(call) = &statement.kind else {
                return Err("array borrow requires immediate index call".into());
            };
            require(
                call.call.args.len() == 2,
                "index requires exactly two arguments",
            )?;
            let l::Operand::Move(receiver) = &call.call.args[0] else {
                return Err("index must consume its shared array loan".into());
            };
            require(
                local(receiver)? == borrow && ref_shape(receiver.ty.get(), profile)? == Some(shape),
                "index receiver mismatch",
            )?;
            let l::Type::Ref(receiver_region, _, _) = receiver.ty.get() else {
                unreachable!()
            };
            let l::Type::Ref(declared_region, _, _) = locals[&borrow] else {
                unreachable!()
            };
            require(
                receiver_region == declared_region,
                "array loan region mismatch",
            )?;
            scalar_operand(&call.call.args[1], &locals, c::UInt::Usize, profile)?;
            let reference = local(&call.dest)?;
            require(
                scalar_refs.get(&reference).copied() == Some(scalar_reference(call.dest.ty.get())?)
                    && scalar_reference(call.dest.ty.get())?.1 == shape.element
                    && read_refs.insert(reference),
                "index return-reference mismatch/reuse",
            )?;
            let callee = index_callee(source, call, shape)?;
            pending = Some(Pending::Read(ReadSite {
                array,
                borrow,
                reference,
                destination: usize::MAX,
                callee,
                shape,
            }));
            continue;
        }
        match &statement.kind {
            l::StatementKind::Assign(dest, value) => {
                let root = local(dest).ok();
                if let Some(&shape) = root.and_then(|id| plan.arrays.get(&id)) {
                    let id = root.unwrap();
                    let l::Rvalue::Aggregate(aggregate, values) = value else {
                        return Err("array requires one literal aggregate definition; copies/reassignment refused".into());
                    };
                    require(
                        defined.insert(id)
                            && aggregate_shape(aggregate, profile)? == shape
                            && self::shape(dest.ty.get(), profile)? == shape
                            && values.len() as u64 == u64::from(shape.length),
                        "array definition metadata/count mismatch or reassignment",
                    )?;
                    for operand in values {
                        scalar_operand(operand, &locals, shape.element, profile)?;
                    }
                } else if let Some(&shape) = root.and_then(|id| array_refs.get(&id)) {
                    let borrow = root.unwrap();
                    let l::Rvalue::Ref(reference) = value else {
                        return Err("array loans cannot be copied/aliased".into());
                    };
                    require(
                        matches!(reference.kind, l::BorrowKind::Shared)
                            && ref_shape(dest.ty.get(), profile)? == Some(shape)
                            && borrowed.insert(borrow),
                        "array borrow must be uniquely shared",
                    )?;
                    let array = local(&reference.place)?;
                    require(
                        plan.arrays.get(&array) == Some(&shape)
                            && self::shape(reference.place.ty.get(), profile)? == shape,
                        "borrowed array shape mismatch",
                    )?;
                    let l::Type::Ref(actual_region, _, _) = dest.ty.get() else {
                        unreachable!()
                    };
                    let l::Type::Ref(expected_region, _, _) = locals[&borrow] else {
                        unreachable!()
                    };
                    require(
                        actual_region == expected_region,
                        "borrow assignment region mismatch",
                    )?;
                    pointer_metadata(&reference.ptr_metadata)?;
                    pending = Some(Pending::Borrow {
                        array,
                        borrow,
                        shape,
                    });
                } else {
                    plain_place(dest)?;
                    plain_rvalue(value)?;
                }
            }
            l::StatementKind::Borrowck(l::Borrowck::FakeRead(place)) => {
                if let Ok(id) = local(place)
                    && let Some(&shape) = plan.arrays.get(&id)
                {
                    require(
                        self::shape(place.ty.get(), profile)? == shape,
                        "FakeRead array type mismatch",
                    )?;
                } else {
                    plain_place(place)?;
                }
            }
            l::StatementKind::Call(call) => {
                plain_place(&call.dest)?;
                for operand in &call.call.args {
                    plain_operand(operand)?;
                }
            }
            l::StatementKind::Return | l::StatementKind::Panic(_) => {}
            l::StatementKind::StorageLive(_) | l::StatementKind::StorageDead(_) => unreachable!(),
            _ => {
                return Err(
                    "array-bearing functions require the initial straight-line subset".into(),
                );
            }
        }
    }
    require(
        pending.is_none()
            && borrowed.len() == array_refs.len()
            && read_refs.len() == scalar_refs.len(),
        "unconsumed/escaping/unused reference local",
    )?;
    Ok(Some(plan))
}
