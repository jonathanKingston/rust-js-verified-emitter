use js_tooling::{Binary, Expr, ModuleBuilder, Stmt, Symbol};
use std::{collections::BTreeMap, error::Error};

use crate::{
    bindings::{Arg, Binding, HEADER, Plan, Receiver, ResultPolicy, Rust},
    idl::{Idl, Signature, Value},
};

const CAPABILITIES: &[&str] = &[
    "documentRoot",
    "windowRoot",
    "queryRoot",
    "element",
    "htmlElement",
    "input",
    "invoke",
    "read",
    "write",
    "put",
    "stringify",
    "number",
    "optional",
    "eventClosest",
    "keyboardKey",
    "eventRead",
    "eventElement",
    "eventMethod",
    "listen",
    "unlisten",
];

type Capabilities = BTreeMap<&'static str, Symbol>;

pub fn generate(idl: &Idl<'_>, bindings: &[Binding]) -> Result<String, Box<dyn Error>> {
    let mut module = ModuleBuilder::new();
    let bind = module.symbol("bindDom")?;
    let capability = module.symbol("capability")?;
    let register = module.symbol("register")?;
    let mut body = Vec::new();
    let mut caps = BTreeMap::new();
    for &name in CAPABILITIES {
        let symbol = module.symbol(name)?;
        let initializer = Expr::call(Expr::local(&capability), vec![Expr::string(name)]);
        body.push(Stmt::constant(&symbol, initializer));
        caps.insert(name, symbol);
    }
    for binding in bindings {
        let function = module.symbol(&binding.symbol)?;
        let params = binding
            .params
            .iter()
            .map(|(name, _)| module.symbol(name))
            .collect::<Result<Vec<_>, _>>()?;
        let operation = lower(idl, binding, &params, &caps)
            .map_err(|error| format!("{}: {error}", binding.symbol))?;
        let statement = if binding.result == Rust::Unit {
            Stmt::expression(operation)
        } else {
            Stmt::return_(operation)
        };
        body.push(Stmt::function(&function, params, vec![statement]));
        body.push(Stmt::expression(Expr::call(
            Expr::local(&register),
            vec![Expr::string(&binding.symbol), Expr::local(&function)],
        )));
    }
    let bind_function = Stmt::function(&bind, vec![capability, register], body);
    let output = module.finish(vec![bind_function], vec![("bindDom".into(), bind)])?;
    Ok(format!("{HEADER}{}", output.source()))
}

fn call(caps: &Capabilities, capability: &str, args: Vec<Expr>) -> Expr {
    Expr::call(Expr::local(&caps[capability]), args)
}

fn receiver(
    idl: &Idl<'_>,
    kind: Receiver,
    params: &[Symbol],
    caps: &Capabilities,
) -> Result<Expr, String> {
    let name = match kind {
        Receiver::Document => return Ok(call(caps, "documentRoot", vec![])),
        Receiver::QueryRoot => "queryRoot",
        Receiver::Element => "element",
        Receiver::Html => "htmlElement",
        Receiver::Input => "input",
        Receiver::ClassList => {
            let list = read(
                idl,
                "Element",
                "classList",
                &Value::Object(Receiver::ClassList.interface()),
            )?;
            let element = call(caps, "element", vec![Expr::local(&params[0])]);
            return Ok(call(caps, "read", vec![element, Expr::string(list)]));
        }
    };
    Ok(call(caps, name, vec![Expr::local(&params[0])]))
}

fn argument(arg: Arg, binding: &Binding, params: &[Symbol], caps: &Capabilities) -> Expr {
    match arg {
        Arg::Forward(i) if binding.params[i].1 == Rust::ElementRef => {
            call(caps, "element", vec![Expr::local(&params[i])])
        }
        Arg::Forward(i) => Expr::local(&params[i]),
        Arg::Stringify(i) => call(caps, "stringify", vec![Expr::local(&params[i])]),
        Arg::Literal(text) => Expr::string(text),
    }
}

fn argument_type(arg: Arg, binding: &Binding) -> Result<Value<'static>, String> {
    match arg {
        Arg::Forward(i) => match binding.params[i].1 {
            Rust::Str | Rust::StaticStr | Rust::String => Ok(Value::Text),
            Rust::Bool => Ok(Value::Bool),
            Rust::ElementRef => Ok(Value::Object("Node")),
            _ => Err("argument needs an explicit native projection".into()),
        },
        Arg::Stringify(i) if binding.params[i].1 == Rust::U32 => Ok(Value::Text),
        Arg::Literal(_) => Ok(Value::Text),
        _ => Err("argument disagrees with its native projection".into()),
    }
}

fn lower(
    idl: &Idl<'_>,
    binding: &Binding,
    params: &[Symbol],
    caps: &Capabilities,
) -> Result<Expr, String> {
    let local = |i: usize| Expr::local(&params[i]);
    let native = match binding.plan {
        Plan::Method(kind, name, arguments, policy) => {
            let args = arguments.for_call(kind, params.len());
            let inputs = args
                .iter()
                .map(|&arg| argument_type(arg, binding))
                .collect::<Result<Vec<_>, _>>()?;
            let output = match policy {
                ResultPolicy::Native => result_type(binding.result)?,
                ResultPolicy::IgnoreNode => Value::Object("Node"),
                ResultPolicy::NumericId => optional(Value::Text),
                ResultPolicy::ElementTarget => {
                    return Err("only event reads project event targets".into());
                }
            };
            let member = method(idl, kind.interface(), name, &inputs, &output)?;
            if matches!(kind, Receiver::QueryRoot) {
                method(idl, Receiver::Document.interface(), name, &inputs, &output)?;
            }
            let mut arguments = vec![receiver(idl, kind, params, caps)?, Expr::string(member)];
            arguments.extend(args.iter().map(|&arg| argument(arg, binding, params, caps)));
            let invocation = call(caps, "invoke", arguments);
            match policy {
                ResultPolicy::Native | ResultPolicy::ElementTarget => {
                    lift(caps, binding.result, invocation)
                }
                ResultPolicy::IgnoreNode => invocation,
                ResultPolicy::NumericId => call(caps, "number", vec![invocation]),
            }
        }
        Plan::Read(kind, name) => {
            let member = read(idl, kind.interface(), name, &result_type(binding.result)?)?;
            lift(
                caps,
                binding.result,
                call(
                    caps,
                    "read",
                    vec![receiver(idl, kind, params, caps)?, Expr::string(member)],
                ),
            )
        }
        Plan::Write(kind, name, arguments) => {
            let args = arguments.for_call(kind, params.len());
            let [source] = args.as_slice() else {
                return Err("attribute setter needs exactly one argument".into());
            };
            let member = attribute(
                idl,
                kind.interface(),
                name,
                &argument_type(*source, binding)?,
                true,
            )?;
            call(
                caps,
                "write",
                vec![
                    receiver(idl, kind, params, caps)?,
                    Expr::string(member),
                    argument(*source, binding, params, caps),
                ],
            )
        }
        Plan::Closest(name) => {
            let target = read(
                idl,
                "Event",
                "target",
                &optional(Value::Object("EventTarget")),
            )?;
            let [_, _] = params else {
                return Err("event closest requires one selector argument".into());
            };
            let args = [argument_type(Arg::Forward(1), binding)?];
            let closest = method(idl, "Element", name, &args, &result_type(binding.result)?)?;
            lift(
                caps,
                binding.result,
                call(
                    caps,
                    "eventClosest",
                    vec![
                        local(0),
                        local(1),
                        Expr::string(target),
                        Expr::string(closest),
                    ],
                ),
            )
        }
        Plan::Key(name) => {
            let member = read(idl, "KeyboardEvent", name, &result_type(binding.result)?)?;
            call(caps, "keyboardKey", vec![local(0), Expr::string(member)])
        }
        Plan::EventMethod(name) => {
            let [_] = params else {
                return Err("event methods take no arguments".into());
            };
            let member = method(idl, "Event", name, &[], &result_type(binding.result)?)?;
            call(caps, "eventMethod", vec![local(0), Expr::string(member)])
        }
        Plan::EventRead(name) => {
            let member = read(idl, "Event", name, &result_type(binding.result)?)?;
            call(caps, "eventRead", vec![local(0), Expr::string(member)])
        }
        Plan::EventElement(name) => {
            if binding.result != Rust::MaybeElement {
                return Err("event targets project only to Option<Element>".into());
            }
            let member = read(idl, "Event", name, &optional(Value::Object("EventTarget")))?;
            lift(
                caps,
                binding.result,
                call(caps, "eventElement", vec![local(0), Expr::string(member)]),
            )
        }
        Plan::Hash(name) => {
            let location = read(idl, "Window", "location", &Value::Object("Location"))?;
            let hash = read(idl, "Location", name, &result_type(binding.result)?)?;
            let window = call(caps, "windowRoot", vec![]);
            let location = call(caps, "read", vec![window, Expr::string(location)]);
            call(caps, "read", vec![location, Expr::string(hash)])
        }
        Plan::Listen { add, remove } => call(
            caps,
            "listen",
            vec![
                local(0),
                local(1),
                local(2),
                Expr::string(add),
                Expr::string(remove),
            ],
        ),
        Plan::Unlisten => call(caps, "unlisten", vec![local(0)]),
        Plan::TextEq => Expr::binary(Binary::Equal, local(0), local(1)),
    };
    Ok(native)
}

fn optional(value: Value<'static>) -> Value<'static> {
    Value::Optional(Box::new(value))
}

fn result_type(ty: Rust) -> Result<Value<'static>, String> {
    match ty {
        Rust::Unit => Ok(Value::Unit),
        Rust::Bool => Ok(Value::Bool),
        Rust::String => Ok(Value::Text),
        Rust::MaybeString => Ok(optional(Value::Text)),
        Rust::Element => Ok(Value::Object("Element")),
        Rust::MaybeElement => Ok(optional(Value::Object("Element"))),
        _ => Err("result needs an explicit native projection".into()),
    }
}

fn lift(caps: &Capabilities, result: Rust, value: Expr) -> Expr {
    match result {
        Rust::Element | Rust::MaybeElement => call(caps, "put", vec![value]),
        // Rust receives `Option<String>` as the emitter's `null` or `{ value }` form.
        Rust::MaybeString => call(caps, "optional", vec![value]),
        _ => value,
    }
}

fn method<'a>(
    idl: &Idl<'a>,
    receiver: &'static str,
    name: &str,
    supplied: &[Value<'_>],
    expected: &Value<'_>,
) -> Result<&'a str, String> {
    let member = idl.member(receiver, name)?;
    if let Signature::Method { inputs, output } = &member.signature {
        let mut omitted = inputs.iter().skip(supplied.len());
        let variadic = inputs.last().filter(|input| input.variadic);
        let admitted = supplied.iter().enumerate().all(|(i, arg)| {
            inputs
                .get(i)
                .or(variadic)
                .is_some_and(|input| input.value.admits(arg))
        });
        if output == expected && admitted && omitted.all(|arg| arg.optional || arg.variadic) {
            return Ok(member.name);
        }
    }
    Err(format!(
        "{receiver}.{name} does not support {supplied:?} -> {expected:?}: {:?}",
        member.signature
    ))
}

fn read<'a>(
    idl: &Idl<'a>,
    receiver: &'static str,
    name: &str,
    expected: &Value<'_>,
) -> Result<&'a str, String> {
    attribute(idl, receiver, name, expected, false)
}

fn attribute<'a>(
    idl: &Idl<'a>,
    receiver: &'static str,
    name: &str,
    expected: &Value<'_>,
    write: bool,
) -> Result<&'a str, String> {
    let member = idl.member(receiver, name)?;
    if let Signature::Attribute { value, readonly } = &member.signature {
        let compatible = if write {
            !readonly && value.admits(expected)
        } else {
            value == expected
        };
        if compatible {
            return Ok(member.name);
        }
    }
    Err(format!(
        "{receiver}.{name} does not support the {:?} projection: {:?}",
        expected, member.signature
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    const DOM: &str = "
        interface Document {};
        interface Element {};
        interface mixin First {};
        partial interface mixin First {
            Element? querySelector(DOMString selectors);
        };
        Document includes First;
        Element includes First;
    ";

    #[test]
    fn resolves_mixin_on_both_receivers() -> Result<(), String> {
        let idl = Idl::parse(&[("test.idl", DOM)])?;
        for interface in ["Document", "Element"] {
            let result = optional(Value::Object("Element"));
            assert_eq!(
                method(&idl, interface, "querySelector", &[Value::Text], &result)?,
                "querySelector"
            );
            assert!(method(&idl, interface, "querySelector", &[Value::Bool], &result).is_err());
        }
        Ok(())
    }

    #[test]
    fn rejects_ambiguous_and_readonly_members() -> Result<(), String> {
        let extra = "
            partial interface Element {
                Element? querySelector(DOMString selectors);
                readonly attribute DOMString content;
            };
        ";
        let idl = Idl::parse(&[("test.idl", DOM), ("partial.idl", extra)])?;
        assert_eq!(
            idl.member("Element", "querySelector").err().as_deref(),
            Some("expected exactly one definition for Element.querySelector")
        );
        assert!(attribute(&idl, "Element", "content", &Value::Text, true).is_err());
        Ok(())
    }
}
