use weedle::{
    Definition, Definitions, Parse,
    argument::{Argument, ArgumentList},
    attribute::{ExtendedAttribute, ExtendedAttributeList},
    interface::InterfaceMember,
    mixin::MixinMember,
    types::{AttributedType, NonAnyType, ReturnType, SingleType, Type},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IdlType<'a> {
    DomString { nullable: bool },
    Interface { name: &'a str, nullable: bool },
}

#[derive(Debug, PartialEq, Eq)]
pub enum Signature<'a> {
    Method {
        input: IdlType<'a>,
        output: IdlType<'a>,
    },
    Setter(IdlType<'a>),
}

pub struct Member<'a> {
    pub name: &'a str,
    pub signature: Signature<'a>,
}

pub struct Idl<'a>(Definitions<'a>);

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

impl<'a> Idl<'a> {
    pub fn parse(source: &'a str) -> Result<Self, String> {
        // weedle::parse asserts that no input remains. Keep the unparsed offset.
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
        Ok(Self(definitions))
    }

    pub fn member(&self, receiver: &'a str, member: &str) -> Result<Member<'a>, String> {
        let lineage = self.lineage(receiver)?;
        let direct = lineage
            .iter()
            .flat_map(|&owner| self.interface_members(owner));
        let included = self.0.iter().filter_map(|definition| match definition {
            Definition::IncludesStatement(link) if lineage.contains(&link.lhs_identifier.0) => {
                Some(link.rhs_identifier.0)
            }
            _ => None,
        });
        let mut mixed = Vec::new();
        for owner in included {
            let primary = exactly_one(
                self.0.iter().filter_map(|definition| match definition {
                    Definition::InterfaceMixin(mixin) if mixin.identifier.0 == owner => {
                        Some(&mixin.members.body)
                    }
                    _ => None,
                }),
                owner,
            )?;
            let partials = self.0.iter().filter_map(|definition| match definition {
                Definition::PartialInterfaceMixin(mixin) if mixin.identifier.0 == owner => {
                    Some(&mixin.members.body)
                }
                _ => None,
            });
            mixed.extend(
                std::iter::once(primary)
                    .chain(partials)
                    .flatten()
                    .map(Candidate::Mixin),
            );
        }
        let matching = direct.chain(mixed).filter_map(|candidate| {
            let name = candidate.name()?;
            (name == member).then_some((name, candidate))
        });
        let qualified = format!("{receiver}.{member}");
        let (name, candidate) = exactly_one(matching, &qualified)?;
        let signature = candidate
            .signature()
            .map_err(|err| format!("{qualified}: {err}"))?;
        Ok(Member { name, signature })
    }

    fn lineage(&self, first: &'a str) -> Result<Vec<&'a str>, String> {
        let mut lineage = Vec::new();
        let mut next = Some(first);
        while let Some(name) = next {
            if lineage.contains(&name) {
                return Err(format!("inheritance cycle at {name}"));
            }
            let interface = exactly_one(
                self.0.iter().filter_map(|def| match def {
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

    fn interface_members(&self, owner: &'a str) -> impl Iterator<Item = Candidate<'_, 'a>> {
        self.0
            .iter()
            .filter_map(move |def| match def {
                Definition::Interface(iface) if iface.identifier.0 == owner => {
                    Some(&iface.members.body)
                }
                Definition::PartialInterface(iface) if iface.identifier.0 == owner => {
                    Some(&iface.members.body)
                }
                _ => None,
            })
            .flatten()
            .map(Candidate::Interface)
    }
}

fn exactly_one<T>(mut candidates: impl Iterator<Item = T>, what: &str) -> Result<T, String> {
    match (candidates.next(), candidates.next()) {
        (Some(value), None) => Ok(value),
        _ => Err(format!("expected exactly one definition for {what}")),
    }
}

enum Candidate<'d, 'a> {
    Interface(&'d InterfaceMember<'a>),
    Mixin(&'d MixinMember<'a>),
}

impl<'a> Candidate<'_, 'a> {
    fn name(&self) -> Option<&'a str> {
        match self {
            Self::Interface(InterfaceMember::Operation(op)) => {
                op.identifier.as_ref().map(|id| id.0)
            }
            Self::Mixin(MixinMember::Operation(op)) => op.identifier.as_ref().map(|id| id.0),
            Self::Interface(InterfaceMember::Attribute(attr)) => Some(attr.identifier.0),
            Self::Mixin(MixinMember::Attribute(attr)) => Some(attr.identifier.0),
            _ => None,
        }
    }

    fn signature(self) -> Result<Signature<'a>, String> {
        match self {
            Self::Interface(InterfaceMember::Operation(op))
                if op.attributes.is_none() && op.modifier.is_none() && op.special.is_none() =>
            {
                method(&op.args.body, &op.return_type)
            }
            Self::Mixin(MixinMember::Operation(op))
                if op.attributes.is_none() && op.stringifier.is_none() =>
            {
                method(&op.args.body, &op.return_type)
            }
            Self::Interface(InterfaceMember::Attribute(attr))
                if attr.modifier.is_none() && attr.readonly.is_none() =>
            {
                setter(&attr.type_, attr.attributes.as_ref())
            }
            Self::Mixin(MixinMember::Attribute(attr))
                if attr.stringifier.is_none() && attr.readonly.is_none() =>
            {
                setter(&attr.type_, attr.attributes.as_ref())
            }
            _ => Err("unsupported operation or writable attribute".into()),
        }
    }
}

fn method<'a>(args: &ArgumentList<'a>, result: &ReturnType<'a>) -> Result<Signature<'a>, String> {
    let [Argument::Single(input)] = args.list.as_slice() else {
        return Err("method must take one required argument".into());
    };
    if input.optional.is_some() || input.attributes.is_some() || input.type_.attributes.is_some() {
        return Err("unsupported argument annotations".into());
    }
    let ReturnType::Type(output) = result else {
        return Err("method must return a value".into());
    };
    Ok(Signature::Method {
        input: idl_type(&input.type_.type_)?,
        output: idl_type(output)?,
    })
}

fn setter<'a>(
    ty: &AttributedType<'a>,
    attributes: Option<&ExtendedAttributeList<'a>>,
) -> Result<Signature<'a>, String> {
    // The native browser setter handles custom-element reactions.
    let supported = matches!(attributes.map(|attrs| attrs.body.list.as_slice()),
        Some([ExtendedAttribute::NoArgs(attr)]) if (attr.0).0 == "CEReactions");
    if !supported || ty.attributes.is_some() {
        return Err("expected a plain attribute type and [CEReactions]".into());
    }
    Ok(Signature::Setter(idl_type(&ty.type_)?))
}

fn idl_type<'a>(ty: &Type<'a>) -> Result<IdlType<'a>, String> {
    match ty {
        Type::Single(SingleType::NonAny(NonAnyType::DOMString(value))) => Ok(IdlType::DomString {
            nullable: value.q_mark.is_some(),
        }),
        Type::Single(SingleType::NonAny(NonAnyType::Identifier(value))) => Ok(IdlType::Interface {
            name: value.type_.0,
            nullable: value.q_mark.is_some(),
        }),
        _ => Err(format!("unsupported type: {ty:?}")),
    }
}
