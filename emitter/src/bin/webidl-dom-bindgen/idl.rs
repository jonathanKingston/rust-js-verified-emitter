use weedle::{
    Definition, Definitions, Parse,
    argument::Argument,
    attribute::ExtendedAttribute,
    interface::InterfaceMember,
    mixin::MixinMember,
    types::{NonAnyType, ReturnType, SingleType, Type},
};

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct IdlType<'a> {
    pub name: &'a str,
    pub nullable: bool,
}

pub struct Surface<'a> {
    pub query: &'a str,
    pub selector_type: IdlType<'a>,
    pub query_result: IdlType<'a>,
    pub text: &'a str,
    pub text_type: IdlType<'a>,
}

pub fn without_wildcard_exposures(source: &str) -> String {
    // weedle2 5.0.0 cannot parse these exposure annotations. Preserve line numbers.
    source
        .split_inclusive('\n')
        .map(|line| {
            if line.trim() == "[Exposed=*]" {
                "\n"
            } else {
                line
            }
        })
        .collect()
}

fn idl_type<'a>(ty: &Type<'a>) -> Result<IdlType<'a>, String> {
    let (name, nullable) = match ty {
        Type::Single(SingleType::NonAny(NonAnyType::DOMString(value))) => {
            ("DOMString", value.q_mark.is_some())
        }
        Type::Single(SingleType::NonAny(NonAnyType::Identifier(value))) => {
            (value.type_.0, value.q_mark.is_some())
        }
        _ => return Err(format!("unsupported type: {ty:?}")),
    };
    Ok(IdlType { name, nullable })
}

fn exactly_one<T>(mut candidates: impl Iterator<Item = T>, what: &str) -> Result<T, String> {
    match (candidates.next(), candidates.next()) {
        (Some(value), None) => Ok(value),
        _ => Err(format!("expected exactly one definition for {what}")),
    }
}

fn lineage<'a>(definitions: &Definitions<'a>, first: &'a str) -> Result<Vec<&'a str>, String> {
    let mut lineage = Vec::new();
    let mut next = Some(first);
    while let Some(name) = next {
        if lineage.contains(&name) {
            return Err(format!("inheritance cycle at {name}"));
        }
        let interface = exactly_one(
            definitions.iter().filter_map(|def| match def {
                Definition::Interface(iface) if iface.identifier.0 == name => Some(iface),
                _ => None,
            }),
            name,
        )?;
        lineage.push(name);
        next = interface
            .inheritance
            .as_ref()
            .map(|parent| parent.identifier.0);
    }
    Ok(lineage)
}

fn interface_members<'d, 'a>(
    definitions: &'d Definitions<'a>,
    name: &'a str,
) -> impl Iterator<Item = &'d InterfaceMember<'a>> {
    definitions
        .iter()
        .filter_map(move |def| match def {
            Definition::Interface(iface) if iface.identifier.0 == name => Some(&iface.members.body),
            Definition::PartialInterface(iface) if iface.identifier.0 == name => {
                Some(&iface.members.body)
            }
            _ => None,
        })
        .flatten()
}

fn parse_dom(source: &str) -> Result<Definitions<'_>, String> {
    // weedle::parse asserts that no input remains. Keep the unparsed offset for diagnostics.
    let (remaining, definitions) =
        Definitions::parse(source).map_err(|err| format!("weedle2: {err:?}"))?;
    if !remaining.trim().is_empty() {
        let offset = source.len() - remaining.len();
        let line = source[..offset]
            .bytes()
            .filter(|byte| *byte == b'\n')
            .count()
            + 1;
        let preview = remaining.trim_start().chars().take(180).collect::<String>();
        return Err(format!("weedle2 stopped at dom.idl:{line}: {preview}"));
    }
    Ok(definitions)
}

pub fn resolve(source: &str) -> Result<Surface<'_>, String> {
    let definitions = parse_dom(source)?;
    let document = lineage(&definitions, "Document")?;
    let element = lineage(&definitions, "Element")?;

    for chain in [&document, &element] {
        let receiver = chain[0];
        exactly_one(
            definitions.iter().filter_map(|def| match def {
                Definition::IncludesStatement(link)
                    if chain.contains(&link.lhs_identifier.0)
                        && link.rhs_identifier.0 == "ParentNode" =>
                {
                    Some(link)
                }
                _ => None,
            }),
            &format!("{receiver} includes ParentNode"),
        )?;
        if chain.iter().any(|owner| {
            interface_members(&definitions, owner).any(|member| {
                matches!(member, InterfaceMember::Operation(op)
                    if op.identifier.as_ref().is_some_and(|id| id.0 == "querySelector"))
            })
        }) {
            return Err(format!(
                "direct or inherited querySelector overload on {receiver}"
            ));
        }
    }
    let parent = exactly_one(
        definitions.iter().filter_map(|def| match def {
            Definition::InterfaceMixin(mixin) if mixin.identifier.0 == "ParentNode" => Some(mixin),
            _ => None,
        }),
        "ParentNode",
    )?;
    let partials = definitions.iter().filter_map(|def| match def {
        Definition::PartialInterfaceMixin(mixin) if mixin.identifier.0 == parent.identifier.0 => {
            Some(&mixin.members.body)
        }
        _ => None,
    });
    let query = exactly_one(
        std::iter::once(&parent.members.body)
            .chain(partials)
            .flatten()
            .filter_map(|member| match member {
                MixinMember::Operation(op)
                    if op
                        .identifier
                        .as_ref()
                        .is_some_and(|id| id.0 == "querySelector") =>
                {
                    Some(op)
                }
                _ => None,
            }),
        "ParentNode.querySelector",
    )?;
    let [Argument::Single(selector)] = query.args.body.list.as_slice() else {
        return Err("querySelector must take one required selector".into());
    };
    let ReturnType::Type(result) = &query.return_type else {
        return Err("querySelector must return an Element?".into());
    };
    let text = exactly_one(
        element.iter().flat_map(|&owner| {
            interface_members(&definitions, owner).filter_map(move |member| match member {
                InterfaceMember::Attribute(attr) if attr.identifier.0 == "textContent" => {
                    Some(attr)
                }
                _ => None,
            })
        }),
        "Element.textContent",
    )?;
    let surface = Surface {
        query: query.identifier.as_ref().unwrap().0,
        selector_type: idl_type(&selector.type_.type_)?,
        query_result: idl_type(result)?,
        text: text.identifier.0,
        text_type: idl_type(&text.type_.type_)?,
    };
    let Some([ExtendedAttribute::NoArgs(reactions)]) = text
        .attributes
        .as_ref()
        .map(|attrs| attrs.body.list.as_slice())
    else {
        return Err("expected [CEReactions] on Node.textContent".into());
    };
    let reactions = (reactions.0).0;
    if selector.optional.is_some()
        || selector.attributes.is_some()
        || selector.type_.attributes.is_some()
        || query.attributes.is_some()
        || query.stringifier.is_some()
        || surface.selector_type
            != (IdlType {
                name: "DOMString",
                nullable: false,
            })
        || surface.query_result
            != (IdlType {
                name: "Element",
                nullable: true,
            })
        || text.readonly.is_some()
        || text.modifier.is_some()
        || text.type_.attributes.is_some()
        || reactions != "CEReactions"
        || surface.text_type
            != (IdlType {
                name: "DOMString",
                nullable: true,
            })
    {
        return Err("unsupported selector or textContent signature".into());
    }
    Ok(surface)
}
