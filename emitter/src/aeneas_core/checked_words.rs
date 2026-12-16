//! Closed checked methods with immediate consumption of their Option.
//! No external source, target width, callback or public Option arguments.
use super::*;
use crate::scalar_core::word_methods::Method;
use serde_json::json;

const BAD: &str = "expected checked word roots with immediate Option consumption";
const U32: c::Type = c::Type::UInt(c::UInt::U32);

pub(super) fn ty(v: &Value) -> Result<Scalar> {
    Ok(if v == "u32" {
        Scalar::Named(Primitive::U32)
    } else if v == "i32" {
        Scalar::Named(Primitive::I32)
    } else if v == "bool" {
        Scalar::Named(Primitive::Bool)
    } else if *v == json!({"option":"u32"}) {
        Scalar::Option {
            option: OptionPayload::U32,
        }
    } else if *v == json!({"option":"i32"}) {
        Scalar::Option {
            option: OptionPayload::I32,
        }
    } else {
        return Err(BAD.into());
    })
}

fn fallback(v: &Value, word: c::Type) -> bool {
    match (word, parts(v)) {
        (U32, Ok(("literal", [n]))) => n.as_u64().is_some_and(|n| u32::try_from(n).is_ok()),
        (c::Type::I32, Ok(("signed_literal", [n]))) => {
            n.as_i64().is_some_and(|n| i32::try_from(n).is_ok())
        }
        _ => false,
    }
}

fn method(name: &str, word: c::Type) -> Result<Method> {
    if word == c::Type::I32 && name == "checked_rem" {
        return Err("signed checked remainder has no Rust agreement at the minimum value".into());
    }
    Method::checked_binary(name).ok_or_else(|| BAD.into())
}

fn bind(v: &Value, word: c::Type, left: Value, right: Value) -> Result<&Value> {
    let ("bind", [payload, value, tail]) = parts(v)? else {
        return Err(BAD.into());
    };
    let ("ret", [expr]) = parts(value)? else {
        return Err(BAD.into());
    };
    let (name, [a, b]) = parts(expr)? else {
        return Err(BAD.into());
    };
    if *a != left
        || *b != right
        || ty(payload)?.core() != c::Type::Option(c::OptionPayload::of(word).ok_or(BAD)?)
    {
        return Err(BAD.into());
    }
    method(name, word)?;
    Ok(tail)
}

fn handler(f: &Declaration) -> bool {
    let [Scalar::Option { option }] = f.parameters.as_slice() else {
        return false;
    };
    let Ok(("match_option", [p, no, yes])) = parts(&f.body) else {
        return false;
    };
    if *p != json!(["param", 0]) {
        return false;
    }
    if f.result.core() == c::Type::Bool {
        return *no == json!(["ret", ["boolean", false]])
            && *yes == json!(["ret", ["boolean", true]]);
    }
    let Ok(("ret", [default])) = parts(no) else {
        return false;
    };
    c::OptionPayload::of(f.result.core()) == Some(option.core())
        && fallback(default, f.result.core())
        && *yes == json!(["ret", ["local", 0]])
}

fn root(f: &Declaration, helpers: &[Declaration], used: &mut Vec<String>) -> Result<()> {
    let [x, y] = f.parameters.as_slice() else {
        return Err(BAD.into());
    };
    let word = x.core();
    if !matches!(word, U32 | c::Type::I32) || y.core() != word {
        return Err(BAD.into());
    }
    let tail = bind(&f.body, word, json!(["param", 0]), json!(["param", 1]))?;
    if let ("call", [callee, args]) = parts(tail)? {
        let name = callee.as_str().ok_or(BAD)?;
        let h = helpers.iter().find(|h| h.name == name).ok_or(BAD)?;
        if *args != json!([["local", 0]])
            || h.result.core() != f.result.core()
            || h.parameters[0].core() != c::Type::Option(c::OptionPayload::of(word).ok_or(BAD)?)
        {
            return Err(BAD.into());
        }
        if !used.contains(&h.name) {
            used.push(h.name.clone());
        }
        return Ok(());
    }
    let ("match_option", [p, no, yes]) = parts(tail)? else {
        return Err(BAD.into());
    };
    let ("ret", [default]) = parts(no)? else {
        return Err(BAD.into());
    };
    if *p != json!(["local", 0]) || f.result.core() != word || !fallback(default, word) {
        return Err(BAD.into());
    }
    if *yes == json!(["ret", ["local", 1]]) {
        return Ok(());
    }
    let inner = bind(yes, word, json!(["local", 1]), json!(["param", 0]))?;
    let ("match_option", [q, fail, success]) = parts(inner)? else {
        return Err(BAD.into());
    };
    let ("ret", [other]) = parts(fail)? else {
        return Err(BAD.into());
    };
    if *q != json!(["local", 2])
        || !fallback(other, word)
        || *success != json!(["ret", ["local", 3]])
    {
        return Err(BAD.into());
    }
    Ok(())
}

pub(crate) fn lower(input: &[u8], roots: &[String]) -> Result<crate::compilation::Program> {
    let d: Document<Declaration<Value, Value>> = serde_json::from_slice(input).map_err(|_| BAD)?;
    if d.version != 1
        || roots.is_empty()
        || d.functions.len() > 256
        || d.functions
            .iter()
            .take(roots.len())
            .map(|f| &f.name)
            .ne(roots)
        || !d.hosts.is_empty()
        || !d.enums.is_empty()
        || !d.records.is_empty()
        || serde_json::from_slice::<Value>(input)
            .map_err(|_| BAD)?
            .get("source_target")
            .is_some()
    {
        return Err(BAD.into());
    }
    let functions = d
        .functions
        .into_iter()
        .map(|f| {
            Ok(Declaration {
                name: f.name,
                body: f.body,
                result: ty(&f.result)?,
                parameters: f.parameters.iter().map(ty).collect::<Result<_>>()?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let (public, private) = functions.split_at(roots.len());
    if !private.iter().all(handler) {
        return Err(BAD.into());
    }
    let mut used = Vec::new();
    for f in public {
        root(f, private, &mut used)?;
    }
    if private.iter().map(|f| &f.name).ne(&used) {
        return Err(BAD.into());
    }
    lower_scalar_document(
        Document {
            version: d.version,
            functions,
            records: d.records,
            enums: d.enums,
            hosts: d.hosts,
            source_target: None,
        },
        roots,
        Features::CheckedWords,
    )
}

impl Lower<'_> {
    pub(super) fn checked_word(
        &mut self,
        name: &str,
        a: &Value,
        b: &Value,
        frame: &[(c::ValueId, c::Type)],
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        let (left, word) = self.expression(a, frame, out)?;
        let (right, rhs) = self.expression(b, frame, out)?;
        if !matches!(word, U32 | c::Type::I32) || rhs != word {
            return Err(BAD.into());
        }
        let operation = method(name, word)?.binary(word, left, right, |op| self.push(out, op))?;
        Ok((
            self.push(out, operation),
            c::Type::Option(c::OptionPayload::of(word).ok_or(BAD)?),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture(body: Value) -> Value {
        json!({"version":1,"functions":[{"name":"Numbers.f","parameters":["i32","i32"],"result":"i32","body":body}]})
    }

    #[test]
    fn later_checked_method_only_sees_a_successful_payload() {
        let roots = ["Numbers.f".to_string()];
        let doc = fixture(json!(["bind",{"option":"i32"},
            ["ret",["checked_add",["param",0],["param",1]]],
            ["match_option",["local",0],["ret",["signed_literal",0]],
                ["bind",{"option":"i32"},["ret",["checked_mul",["local",1],["param",0]]],
                 ["match_option",["local",2],["ret",["signed_literal",1]],["ret",["local",3]]]]]]));
        let bytes = serde_json::to_vec(&doc).unwrap();
        assert!(super::super::lower(&bytes, &roots).is_err());
        assert!(super::super::word_bits::lower(&bytes, &roots).is_err());
        let f = lower(&bytes, &roots)
            .unwrap()
            .functions
            .into_iter()
            .next()
            .unwrap()
            .validate(c::PointerWidth::Bits64)
            .unwrap();
        for (x, n, expected) in [
            (i32::MAX, 1, 0),
            (50000, 1, 1),
            (2, 3, 10),
            (-2, 3, -2),
            (7, -7, 0),
        ] {
            assert_eq!(
                f.execute(&[c::Value::I32(x), c::Value::I32(n)]),
                Ok(c::Value::I32(expected))
            );
        }
        for (path, wrong) in [
            ("/body/2/1/0", json!("checked_rem")),
            ("/body/2/1/0", json!("wrapping_add")),
            ("/body/1/option", json!("u32")),
            ("/body/3/3/2/1/1", json!(["local", 0])),
            ("/body/3/3/2/1/2", json!(["param", 1])),
            ("/body/3/3/3/1", json!(["local", 0])),
            ("/body/3/3/3/3", json!(["ret", ["local", 1]])),
        ] {
            let mut bad = doc.clone();
            *bad["functions"][0].pointer_mut(path).unwrap() = wrong;
            assert!(
                lower(&serde_json::to_vec(&bad).unwrap(), &roots).is_err(),
                "{path}"
            );
        }
    }

    #[test]
    fn only_private_typed_option_consumers_may_follow_a_checked_method() {
        let root = "Numbers.f".to_string();
        let private = "Numbers.present".to_string();
        let mut doc = fixture(
            json!(["bind",{"option":"i32"},["ret",["checked_sub",["param",0],["param",1]]],
                    ["call",private,[["local",0]]]]),
        );
        doc["functions"][0]["result"] = json!("bool");
        doc["functions"].as_array_mut().unwrap().push(json!({"name":private,
            "parameters":[{"option":"i32"}],"result":"bool",
            "body":["match_option",["param",0],["ret",["boolean",false]],["ret",["boolean",true]]]}));
        let original = serde_json::to_vec(&doc).unwrap();
        assert!(lower(&original, std::slice::from_ref(&root)).is_ok());
        assert!(lower(&original, &[root.clone(), private]).is_err());
        for (path, wrong) in [
            ("/0/body/3/1", json!("Numbers.other")),
            ("/1/parameters/0/option", json!("u32")),
            ("/1/body/2/1", json!(["boolean", true])),
            ("/1/body/1", json!(["local", 0])),
        ] {
            let mut bad = doc.clone();
            *bad["functions"].pointer_mut(path).unwrap() = wrong;
            assert!(
                lower(
                    &serde_json::to_vec(&bad).unwrap(),
                    std::slice::from_ref(&root)
                )
                .is_err(),
                "{path}"
            );
        }
    }
}
