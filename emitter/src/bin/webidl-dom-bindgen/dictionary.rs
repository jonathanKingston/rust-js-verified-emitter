//! Web IDL dictionaries and enums that js-dom members take as options.
//!
//! A dictionary is a Rust struct with web-sys's `new` and `set_*` methods.
//! Each member is one `u32` on the host ABI: `0` leaves it out, so the
//! browser default applies, and `k` selects the `k`-th allowed value. A
//! boolean allows `false` then `true`. An enum allows its Web IDL values in
//! declaration order, which are also its Rust discriminants.
use std::collections::BTreeMap;

use crate::idl::{Idl, Value};

/// A dictionary and the members js-dom exposes, in ABI order.
#[derive(Debug, PartialEq, Eq)]
pub struct Spec {
    pub name: &'static str,
    pub members: &'static [&'static str],
}

#[derive(Debug)]
pub enum Kind<'a> {
    Bool,
    Enum(&'a str, Vec<&'a str>),
}

pub struct Dictionary<'a> {
    pub spec: &'static Spec,
    pub members: Vec<(&'static str, Kind<'a>)>,
}

pub fn resolve<'a>(idl: &Idl<'a>, spec: &'static Spec) -> Result<Dictionary<'a>, String> {
    let members = spec
        .members
        .iter()
        .map(|&member| {
            let kind = match idl.dictionary_member(spec.name, member)? {
                Value::Bool => Kind::Bool,
                Value::Object(name) => Kind::Enum(name, idl.enum_values(name)?),
                other => {
                    return Err(format!(
                        "{}.{member} has unsupported type {other:?}",
                        spec.name
                    ));
                }
            };
            Ok((member, kind))
        })
        .collect::<Result<_, String>>()?;
    Ok(Dictionary { spec, members })
}

impl Dictionary<'_> {
    /// The runtime's description of the members, such as
    /// `capture:bool;once:bool` or `behavior=auto|instant|smooth`.
    pub fn runtime_spec(&self) -> String {
        self.members
            .iter()
            .map(|(name, kind)| match kind {
                Kind::Bool => format!("{name}:bool"),
                Kind::Enum(_, values) => format!("{name}={}", values.join("|")),
            })
            .collect::<Vec<_>>()
            .join(";")
    }

    fn rust(&self) -> String {
        let name = self.spec.name;
        let fields = self
            .members
            .iter()
            .map(|(member, _)| format!("    {}: u32,", field(member)))
            .collect::<Vec<_>>()
            .join("\n");
        let empty = self
            .members
            .iter()
            .map(|(member, _)| format!("{}: 0", field(member)))
            .collect::<Vec<_>>()
            .join(", ");
        let setters = self
            .members
            .iter()
            .map(|(member, kind)| {
                let field = field(member);
                let (ty, code) = match kind {
                    Kind::Bool => ("bool".to_owned(), "if val { 2 } else { 1 }".to_owned()),
                    Kind::Enum(name, _) => ((*name).to_owned(), "val as u32".to_owned()),
                };
                format!(
                    "    pub fn set_{field}(&mut self, val: {ty}) {{\n        self.{field} = {code};\n    }}"
                )
            })
            .collect::<Vec<_>>()
            .join("\n\n");
        format!(
            "/// The Web IDL `{}` dictionary. Members left unset take the browser default.\n\
             pub struct {name} {{\n{fields}\n}}\n\n\
             impl {name} {{\n    \
             #[allow(clippy::new_without_default, reason = \"trait implementations are outside the emitter subset\")]\n    \
             pub fn new() -> Self {{\n        Self {{ {empty} }}\n    }}\n\n{setters}\n}}",
            self.spec.name
        )
    }
}

fn field(member: &str) -> String {
    crate::table::snake_case(member)
}

/// web-sys's variant name for an enum value, such as `Smooth` for `smooth`.
fn variant(value: &str) -> String {
    value
        .split(['-', '_'])
        .map(|part| {
            let mut chars = part.chars();
            chars.next().map_or_else(String::new, |first| {
                first.to_ascii_uppercase().to_string() + chars.as_str()
            })
        })
        .collect()
}

/// The structs and their enums, each enum once, in a stable order.
pub fn rust(dictionaries: &[Dictionary<'_>]) -> String {
    let mut enums = BTreeMap::new();
    for dictionary in dictionaries {
        for (_, kind) in &dictionary.members {
            if let Kind::Enum(name, values) = kind {
                enums.insert(*name, values);
            }
        }
    }
    let enums = enums.into_iter().map(|(name, values)| {
        let variants = values
            .iter()
            .enumerate()
            .map(|(index, value)| format!("    {} = {},", variant(value), index + 1))
            .collect::<Vec<_>>()
            .join("\n");
        format!("/// The Web IDL `{name}` enum.\n#[repr(u32)]\npub enum {name} {{\n{variants}\n}}")
    });
    dictionaries
        .iter()
        .map(Dictionary::rust)
        .chain(enums)
        .collect::<Vec<_>>()
        .join("\n\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    const IDL: &str = r#"
        enum ScrollBehavior { "auto", "instant", "smooth" };
        dictionary ScrollOptions { ScrollBehavior behavior = "auto"; };
        dictionary ScrollIntoViewOptions : ScrollOptions { boolean center = false; double top; };
    "#;

    #[test]
    fn members_follow_inheritance_and_enum_order() -> Result<(), String> {
        static SPEC: Spec = Spec {
            name: "ScrollIntoViewOptions",
            members: &["behavior", "center"],
        };
        let idl = Idl::parse(&[("test.idl", IDL)])?;
        let dictionary = resolve(&idl, &SPEC)?;
        assert_eq!(
            dictionary.runtime_spec(),
            "behavior=auto|instant|smooth;center:bool"
        );
        let rust = rust(&[dictionary]);
        assert!(rust.contains("pub fn set_behavior(&mut self, val: ScrollBehavior)"));
        assert!(rust.contains("self.center = if val { 2 } else { 1 };"));
        assert!(rust.contains("    Smooth = 3,"));
        Ok(())
    }

    #[test]
    fn unsupported_and_missing_members_are_rejected() -> Result<(), String> {
        let idl = Idl::parse(&[("test.idl", IDL)])?;
        for members in [&["top"][..], &["absent"][..]] {
            let spec = Box::leak(Box::new(Spec {
                name: "ScrollIntoViewOptions",
                members,
            }));
            assert!(resolve(&idl, spec).is_err(), "accepted {members:?}");
        }
        Ok(())
    }
}
