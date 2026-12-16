//! Rust Result data constructed directly or after checked word arithmetic.
//! The effect of arithmetic failure is distinct from returning an Err.
use super::*;
use serde_json::json;

const INVALID: &str = "expected a direct or arithmetic scalar Rust Result";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    aeneas_scalar_results: Arithmetic,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Arithmetic {
    version: u32,
    functions: Vec<Declaration<Output, String>>,
}

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Output {
    Data { result: [String; 2] },
    Nested { result: (Inner, String) },
    Scalar(String),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Inner {
    result: [String; 2],
}

// No source records are admitted in this profile. Only an inner
// Result crossing into another payload uses the first packed record.
pub(crate) const INNER: c::RecordId = c::RecordId(0);

pub(crate) fn inner_layout() -> c::ResultType {
    c::ResultType::new(
        c::ResultPayload::Value(c::OptionPayload::UInt(c::UInt::U32)),
        c::ResultPayload::Value(c::OptionPayload::Bool),
    )
}

fn nested_layout() -> c::ResultType {
    c::ResultType::new(
        c::ResultPayload::Value(c::OptionPayload::Record(INNER)),
        c::ResultPayload::Value(c::OptionPayload::UInt(c::UInt::U32)),
    )
}

fn leaf(ty: &str) -> Result<Primitive> {
    match ty {
        "u32" => Ok(Primitive::U32),
        "bool" => Ok(Primitive::Bool),
        "unit" => Ok(Primitive::Unit),
        _ => Err(INVALID.into()),
    }
}

pub(super) fn payload(ty: c::Type) -> Result<c::ResultPayload> {
    let p = c::OptionPayload::of(ty).ok_or(INVALID)?;
    Ok(c::ResultPayload::Value(p))
}

// The opposite type is present even for an uninhabited arm in the source.
// Check it independently, then require the constructed layout to agree with
// the declared return type in Core validation.
pub(super) fn constructor(
    tag: &str,
    other: &Value,
    ty: c::Type,
    pack: Option<c::FunctionId>,
) -> Result<(c::ResultType, c::ResultArm, Option<c::FunctionId>)> {
    if let c::Type::Result(inner) = ty {
        if tag != "result_ok" || other != "u32" || inner != inner_layout() {
            return Err(INVALID.into());
        }
        return Ok((
            nested_layout(),
            c::ResultArm::Ok,
            Some(pack.ok_or(INVALID)?),
        ));
    }
    if tag == "result_err" && *other == json!({"result":["u32","bool"]}) {
        if pack.is_none() || ty != c::Type::UInt(c::UInt::U32) {
            return Err(INVALID.into());
        }
        return Ok((nested_layout(), c::ResultArm::Err, None));
    }
    let opposite = payload(leaf(other.as_str().ok_or(INVALID)?)?.core())?;
    let value = payload(ty)?;
    match tag {
        "result_ok" => Ok((c::ResultType::new(value, opposite), c::ResultArm::Ok, None)),
        "result_err" => Ok((c::ResultType::new(opposite, value), c::ResultArm::Err, None)),
        _ => Err(INVALID.into()),
    }
}

fn direct(tree: &Value, output: &[String; 2], parameters: &[String]) -> Result<()> {
    let ("ret", [data]) = parts(tree)? else {
        return Err(INVALID.into());
    };
    let (tag, [other, value]) = parts(data)? else {
        return Err(INVALID.into());
    };
    let arm = match tag {
        "result_ok" => 0,
        "result_err" => 1,
        _ => return Err(INVALID.into()),
    };
    let ty = match parts(value)? {
        ("unit", []) => "unit",
        ("literal", [n]) if n.as_u64().is_some_and(|i| u32::try_from(i).is_ok()) => "u32",
        ("boolean", [b]) if b.is_boolean() => "bool",
        ("param", [n]) => {
            let index = usize::try_from(n.as_u64().ok_or(INVALID)?).map_err(|_| INVALID)?;
            parameters.get(index).ok_or(INVALID)?.as_str()
        }
        _ => return Err(INVALID.into()),
    };
    if other != &output[1 - arm] || ty != output[arm] {
        return Err(INVALID.into());
    }
    Ok(())
}

fn operand(v: &Value, arity: usize) -> Result<()> {
    let ("param", [n]) = parts(v)? else {
        return Err(INVALID.into());
    };
    if n.as_u64().is_some_and(|i| i < arity as u64) {
        Ok(())
    } else {
        Err(INVALID.into())
    }
}

fn arm(tree: &Value, arity: usize) -> Result<()> {
    let ("bind", [ty, operation, tail]) = parts(tree)? else {
        return Err(INVALID.into());
    };
    let ("add" | "sub", [a, b]) = parts(operation)? else {
        return Err(INVALID.into());
    };
    let ("ret", [data]) = parts(tail)? else {
        return Err(INVALID.into());
    };
    let ("result_ok" | "result_err", [other, value]) = parts(data)? else {
        return Err(INVALID.into());
    };
    if ty != "u32" || other != "u32" || *value != json!(["local", 0]) {
        return Err(INVALID.into());
    }
    operand(a, arity)?;
    operand(b, arity)
}

/// Only the selected arm may inspect a private word Result payload.
pub(super) fn word_result() -> c::ResultType {
    let word = c::ResultPayload::Value(c::OptionPayload::UInt(c::UInt::U32));
    c::ResultType::new(word, word)
}

fn literal(v: &Value) -> bool {
    matches!(parts(v), Ok(("literal", [n])) if n.as_u64().is_some_and(|i| u32::try_from(i).is_ok()))
}

struct ResultStep<'a> {
    callee: &'a str,
    args: &'a [Value],
    ok: &'a Value,
    err: &'a Value,
}

fn step(tree: &Value, slot: usize) -> Result<ResultStep<'_>> {
    let ("bind", [ty, call, arms]) = parts(tree)? else {
        return Err(INVALID.into());
    };
    let ("call", [callee, args]) = parts(call)? else {
        return Err(INVALID.into());
    };
    let ("match_result", [subject, ok, err]) = parts(arms)? else {
        return Err(INVALID.into());
    };
    if *ty != json!({"result":["u32","u32"]}) || *subject != json!(["local", slot]) {
        return Err(INVALID.into());
    }
    Ok(ResultStep {
        callee: callee.as_str().ok_or(INVALID)?,
        args: args.as_array().ok_or(INVALID)?,
        ok,
        err,
    })
}

// Only parameters and earlier successful payloads can be read as words.
// Each immediate match introduces two locals, the opaque Result, then
// its selected payload. Neither local survives a failed continuation.
fn chain(mut tree: &Value, arity: usize) -> Result<Vec<&str>> {
    let mut callees = Vec::new();
    for i in 0usize..=8 {
        let slot = i * 2;
        let word = |v: &Value| match parts(v) {
            Ok(("local", [j])) => j.as_u64().is_some_and(|j| j < slot as u64 && j % 2 == 1),
            _ => operand(v, arity).is_ok(),
        };
        if let ("bind", [ty, op, tail]) = parts(tree)?
            && let ("add" | "sub", [a, b]) = parts(op)?
        {
            if i == 0
                || ty != "u32"
                || !word(a)
                || !word(b)
                || *tail != json!(["ret", ["result_ok", "u32", ["local", slot]]])
            {
                return Err(INVALID.into());
            }
            return Ok(callees);
        }
        let ResultStep {
            callee,
            args,
            ok,
            err,
        } = step(tree, slot)?;
        if args.len() != 2
            || !args.iter().all(word)
            || *err != json!(["ret", ["result_err", "u32", ["local", slot + 1]]])
        {
            return Err(INVALID.into());
        }
        callees.push(callee);
        tree = ok;
    }
    Err(INVALID.into())
}

fn observer(f: &Declaration) -> Result<&str> {
    let ResultStep {
        callee,
        args,
        ok,
        err,
    } = step(&f.body, 0)?;
    let ("branch", [test, yes, no]) = parts(ok)? else {
        return Err(INVALID.into());
    };
    let ("equal", [compared, tag]) = parts(test)? else {
        return Err(INVALID.into());
    };
    let ("ret", [replacement]) = parts(yes)? else {
        return Err(INVALID.into());
    };
    let ("add", [base, increment]) = parts(err)? else {
        return Err(INVALID.into());
    };
    let word = c::Type::UInt(c::UInt::U32);
    let value = json!(["local", 1]);
    if f.result.core() != word
        || f.parameters.iter().map(|p| p.core()).ne([word, word])
        || args != [json!(["param", 0]), json!(["param", 1])]
        || *compared != value
        || *no != json!(["ret", value])
        || *base != value
        || !literal(tag)
        || !literal(replacement)
        || !literal(increment)
    {
        return Err(INVALID.into());
    }
    Ok(callee)
}

// The outer Err carries the *original* word. Only the Continue
// branch may wrap a comparison result in the second Result.
fn nested(tree: &Value) -> Result<&str> {
    let ResultStep {
        callee,
        args,
        ok,
        err,
    } = step(tree, 0)?;
    let ("branch", [test, yes, no]) = parts(ok)? else {
        return Err(INVALID.into());
    };
    let ("equal", [value, tag]) = parts(test)? else {
        return Err(INVALID.into());
    };
    let ("ret", [outer]) = parts(yes)? else {
        return Err(INVALID.into());
    };
    let ("result_ok", [error, inner]) = parts(outer)? else {
        return Err(INVALID.into());
    };
    let ("result_err", [success, flag]) = parts(inner)? else {
        return Err(INVALID.into());
    };
    if args != [json!(["param", 0]), json!(["param", 1])]
        || *value != json!(["local", 1])
        || !literal(tag)
        || error != "u32"
        || success != "u32"
        || !matches!(parts(flag)?, ("boolean", [b]) if b.is_boolean())
        || *no
            != json!([
                "ret",
                ["result_ok", "u32", ["result_ok", "bool", ["local", 1]]]
            ])
        || *err != json!(["ret",["result_err",{"result":["u32","bool"]},["local",1]]])
    {
        return Err(INVALID.into());
    }
    Ok(callee)
}

pub(crate) struct Lowered {
    pub(crate) inner_pack: Option<c::FunctionId>,
    pub(crate) functions: Vec<c::Function>,
    pub(crate) observers: BTreeSet<usize>,
}

pub(crate) fn lower(input: &[u8], roots: &[String]) -> Result<Lowered> {
    let doc = serde_json::from_slice::<Envelope>(input)
        .map_err(|_| INVALID)?
        .aeneas_scalar_results;
    if doc.version != 1
        || roots.is_empty()
        || roots.len() > 256
        || doc.functions.len() > 256
        || doc
            .functions
            .iter()
            .take(roots.len())
            .map(|f| &f.name)
            .ne(roots)
    {
        return Err(INVALID.into());
    }
    let mut functions = vec![];
    let mut has_result = false;
    let mut inner_pack = None;
    let after_source = c::FunctionId(doc.functions.len());
    let mut observers = BTreeSet::new();
    // Match the resolver's root-first traversal. A trailing declaration
    // must be a producer reached from a checked observer.
    let mut order = roots.to_vec();
    let mut producers = BTreeSet::new();
    let mut direct_producers = BTreeSet::new();
    let mut register = |name: &str| {
        let name = name.to_owned();
        if !order.contains(&name) {
            order.push(name.clone());
        }
        producers.insert(name);
    };
    for f in doc.functions {
        let parameters = f
            .parameters
            .iter()
            .map(|t| leaf(t).map(Scalar::Named))
            .collect::<Result<_>>()?;
        let output = match f.result {
            Output::Data { ref result } => result,
            Output::Nested { result: (ok, err) } => {
                if functions.len() >= roots.len()
                    || f.parameters != ["u32", "u32"]
                    || ok.result != ["u32", "bool"]
                    || err != "u32"
                {
                    return Err(INVALID.into());
                }
                register(nested(&f.body)?);
                inner_pack = Some(after_source);
                functions.push(Declaration {
                    name: f.name,
                    parameters,
                    result: Scalar::DataResult(nested_layout()),
                    body: f.body,
                });
                continue;
            }
            Output::Scalar(ref ty) => {
                let scalar = Declaration {
                    name: f.name,
                    parameters,
                    result: Scalar::Named(leaf(ty)?),
                    body: f.body,
                };
                if functions.len() >= roots.len() {
                    return Err(INVALID.into());
                }
                if !offset::companion(&scalar) {
                    register(observer(&scalar)?);
                    observers.insert(functions.len());
                }
                functions.push(scalar);
                continue;
            }
        };
        has_result = true;
        let arity = f.parameters.len();
        if matches!(parts(&f.body)?, ("bind", _)) {
            if functions.len() >= roots.len()
                || f.parameters.iter().any(|ty| ty != "u32")
                || *output != ["u32", "u32"]
            {
                return Err(INVALID.into());
            }
            for name in chain(&f.body, arity)? {
                register(name);
            }
            functions.push(Declaration {
                name: f.name,
                parameters,
                result: Scalar::DataResult(word_result()),
                body: f.body,
            });
            continue;
        }
        let ("branch", [cond, yes, no]) = parts(&f.body)? else {
            return Err(INVALID.into());
        };
        direct_producers.insert(f.name.clone());
        match parts(cond)? {
            ("param", [n]) => {
                let flag = usize::try_from(n.as_u64().ok_or(INVALID)?).map_err(|_| INVALID)?;
                if !matches!(f.parameters.get(flag),Some(s) if s=="bool")
                    || f.parameters.iter().any(|s| s != "bool" && s != "u32")
                    || output[1] == "unit"
                {
                    return Err(INVALID.into());
                }
                direct(yes, output, &f.parameters)?;
                direct(no, output, &f.parameters)?;
            }
            ("less", [left, right]) => {
                if f.parameters.iter().any(|t| t != "u32") || *output != ["u32", "u32"] {
                    return Err(INVALID.into());
                }
                operand(left, arity)?;
                operand(right, arity)?;
                arm(yes, arity)?;
                arm(no, arity)?;
            }
            _ => return Err(INVALID.into()),
        }
        let result = c::ResultType::new(
            payload(leaf(&output[0])?.core())?,
            payload(leaf(&output[1])?.core())?,
        );
        functions.push(Declaration {
            name: f.name,
            parameters,
            result: Scalar::DataResult(result),
            body: f.body,
        });
    }
    if !has_result
        || !producers.is_subset(&direct_producers)
        || functions.iter().map(|f| &f.name).ne(&order)
    {
        return Err(INVALID.into());
    }
    let word = c::Type::UInt(c::UInt::U32);
    for f in &functions {
        if producers.contains(&f.name)
            && (f.result.core() != c::Type::Result(word_result())
                || f.parameters.iter().map(|p| p.core()).ne([word, word]))
        {
            return Err(INVALID.into());
        }
    }
    let doc = Document {
        version: doc.version,
        functions,
        records: vec![],
        enums: vec![],
        hosts: vec![],
        source_target: None,
    };
    let functions =
        lower_scalar_document(doc, roots, Features::ScalarResults(inner_pack))?.functions;
    Ok(Lowered {
        inner_pack,
        functions,
        observers,
    })
}
