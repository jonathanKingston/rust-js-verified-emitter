//! A first-order Boolean traversal has a pure result and a separate live
//! authority. The entry, loop and captured index have a Lean certificate.
//! Only the original Rust witness licenses the conditional assignment and
//! the order of captures, comparison, write, increment and failure.
use super::*;
use crate::{
    aeneas_drain::layout::{Field, Owned, Shape},
    external_core::{BoolMapLayout, Effects, lower_conditional_bool_map},
    scalar_core::{dispatch_prefix::nominals, vectors::bounded_map::set_all},
};

const ENTRY: &str = "expected the checked Boolean traversal of the original public receiver";
const ROLES: &str = "Boolean traversal requires the original vector and Boolean field";
const LAYOUT: &str = "Boolean traversal layout differs from the original record";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Document {
    conditional_bool_map: Traversal,
    source_target: source_provenance::SourceTarget,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Traversal {
    format: String,
    declaration: String,
    body: String,
    vector_field: usize,
    bool_field: usize,
    layout: Shape,
}

fn product<'a>(
    source: &'a l::Source,
    ns: &str,
    shape: &Shape,
    rust_id: l::Id,
) -> Result<(&'a [Value], String)> {
    let Shape::Record {
        nominal: name,
        fields,
    } = shape
    else {
        return Err(LAYOUT.into());
    };
    let decl = local_nominal(source, rust_id, ns, name, LAYOUT)?;
    let rust = nominals::plain_fields(source, rust_id)?;
    if !decl.item_meta.attr_info.public
        || fields.len() != rust.len()
        || fields.iter().zip(rust).any(|(field, original)| {
            field.name.is_empty()
                || original["name"] != field.name
                || original["is_positional"] != false
        })
    {
        return Err(LAYOUT.into());
    }
    Ok((rust, name.clone()))
}

fn layout(
    source: &l::Source,
    ns: &str,
    role: &Traversal,
    live: &set_all::Witness,
) -> Result<(Owned, BoolMapLayout)> {
    let Shape::Record { fields, .. } = &role.layout else {
        return Err(LAYOUT.into());
    };
    let [
        Field {
            kind: Shape::Vector { element },
            ..
        },
    ] = fields.as_slice()
    else {
        return Err(LAYOUT.into());
    };
    let Shape::Record { fields: row, .. } = element.as_ref() else {
        return Err(LAYOUT.into());
    };
    if live.pointer_width != c::PointerWidth::Bits64
        || live.model == live.task
        || role.vector_field != 0
        || role.vector_field != live.vector_field
        || role.bool_field != live.item_field
        || !matches!(row.get(role.bool_field).map(|f| &f.kind), Some(Shape::Bool))
    {
        return Err(ROLES.into());
    }
    // The source witness checks the actual Vec type, its element identity
    // and both original borrows. Also check every untouched guard field.
    let (_, model_name) = product(source, ns, &role.layout, live.model)?;
    let (rust, row_name) = product(source, ns, element, live.task)?;
    for (field, original) in row.iter().zip(rust) {
        let ty = match field.kind {
            Shape::Bool => json!({"Untagged":{"Scalar":"Bool"}}),
            Shape::U32 => json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}),
            _ => return Err(LAYOUT.into()),
        };
        if original["ty"] != ty {
            return Err(LAYOUT.into());
        }
    }
    let owned = Owned::new(&role.layout)?;
    let tables = owned.tables();
    let id = |name: &str| tables.record_ids.get(name).copied().ok_or(LAYOUT);
    let target = BoolMapLayout {
        model: id(&model_name)?,
        row: id(&row_name)?,
        vector_field: role.vector_field,
        bool_field: role.bool_field,
    };
    Ok((owned, target))
}

pub(crate) fn lower(
    input: &[u8],
    root: &str,
    artifacts: Option<&SourceArtifacts>,
) -> Result<CheckedUpdates> {
    let doc: Document =
        serde_json::from_slice(input).map_err(|e| format!("Aeneas Boolean traversal: {e}"))?;
    let role = doc.conditional_bool_map;
    if role.format != "aeneas-live-set-all-v1"
        || role.declaration != root
        || role.body != format!("{root}_loop.body")
    {
        return Err(ENTRY.into());
    }
    let source = source_provenance::bound_source(Some(&doc.source_target), artifacts)?;
    let (ns, decl) = public_root(&source, root, artifacts, ENTRY)?;
    if !std::ptr::eq(
        source
            .translated
            .fun_decls
            .get(decl.def_id)
            .and_then(Option::as_ref)
            .ok_or(ENTRY)?,
        decl,
    ) {
        return Err(ENTRY.into());
    }
    let live = set_all::check(&source, decl.def_id)?;
    let (owned, target) = layout(&source, ns, &role, &live)?;
    let id = c::FunctionId(0);
    let mut abi = c::ExternalAbi {
        roots: vec![id],
        capabilities: vec![],
    };
    let mut capabilities = vec![];
    let function = lower_conditional_bool_map(
        target,
        &mut Effects {
            function: id,
            capabilities: &mut capabilities,
            abi: &mut abi,
        },
    );
    Ok((
        Program {
            functions: vec![function],
            records: owned.records,
            enums: owned.enums,
        },
        capabilities,
        abi,
    ))
}
