//! The functional source fixes the copy, its result, helper and loop roles.
//! Only the matched original shared borrow can supply the live read order.
use super::*;
use crate::{
    aeneas_drain::layout::{Compare, Owned, Shape},
    external_core::{Effects, snapshot},
    scalar_core::{dispatch_prefix::nominals, vectors::bounded_map::live_snapshot},
};

const ENTRY: &str = "live copy requires the original public traversal and its version helper";
const LINK: &str = "live copy requires the linked String view and owned UTF-8 copy";
const LAYOUT: &str = "live copy layout differs from the selected source records";
const READS: &str = "live copy fields or version disagree with the borrowed traversal";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Document {
    live_copy: CopyPlan,
    source_target: source_provenance::SourceTarget,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CopyPlan {
    format: String,
    declaration: String,
    body: String,
    version: String,
    value: u32,
    model: Shape,
    result: Shape,
    items: usize,
    next: usize,
    fields: [usize; 3],
}

fn check_text(module: &str) -> Result<()> {
    for expected in [
        "\npublic import Aeneas\npublic import AeneasBorrowedText\n",
        concat!(
            "\n@[rust_fun \"alloc::string::{alloc::string::String}::as_str\"]\n",
            "def alloc.string.String.as_str : String → Result Str := AeneasBorrowedText.borrowOwned\n"
        ),
        concat!(
            "\n@[rust_fun\n  \"alloc::string::{core::convert::From<alloc::string::String, &'0 str>}::from\"]\n",
            "def alloc.string.String.Insts.CoreConvertFromShared0Str.from : Str → Result String := AeneasBorrowedText.toOwned\n"
        ),
    ] {
        if module.matches(expected).count() != 1 {
            return Err(LINK.into());
        }
    }
    if module
        .lines()
        .any(|line| line.trim_start().starts_with("axiom "))
    {
        return Err(LINK.into());
    }
    Ok(())
}

fn rows(layout: &Shape, index: usize) -> Result<&Shape> {
    let Shape::Record { fields, .. } = layout else {
        return Err(LAYOUT.into());
    };
    let Some(Shape::Vector { element }) = fields.get(index).map(|f| &f.kind) else {
        return Err(LAYOUT.into());
    };
    Ok(element)
}

fn layout(
    source: &l::Source,
    ns: &str,
    plan: &CopyPlan,
    live: &live_snapshot::LiveSnapshot<'_>,
) -> Result<(Owned, snapshot::Layout)> {
    let w = live.roles();
    if w.pointer_width != c::PointerWidth::Bits64
        || plan.value != w.version_value
        || plan.items != w.input.1
        || plan.next != w.next_id.field
        || plan.fields != w.row_fields.map(|r| r.field)
    {
        return Err(READS.into());
    }
    let owned = Owned::from_roots(&[&plan.model, &plan.result])?;
    let tables = owned.tables();
    let compare = Compare {
        records: &owned.records,
        enums: &owned.enums,
        nominal: Some(&tables),
    };
    let mut ctx = crate::llbc_unit::source_records(source, c::PointerWidth::Bits64, &[], false)?;
    let mut originals = Vec::new();
    for (id, shape) in [
        (w.model, &plan.model),
        (w.task, rows(&plan.model, plan.items)?),
        (w.snapshot, &plan.result),
        (w.saved_task, rows(&plan.result, 2)?),
    ] {
        let (fields, name) = traversal::product(source, ns, shape, id, LAYOUT)?;
        let record = *tables.record_ids.get(&name).ok_or(LAYOUT)?;
        if ctx.ids.insert(id, record).is_some() || !shape.matches(c::Type::Record(record), &compare)
        {
            return Err(LAYOUT.into());
        }
        originals.push((record, fields));
    }
    if owned.records.len() != originals.len() || !owned.enums.is_empty() {
        return Err(LAYOUT.into());
    }
    ctx.layouts.clone_from(&owned.records);
    for (id, fields) in originals {
        for (field, original) in owned.records[id.0].fields.iter().zip(fields) {
            let ty: l::Untagged<l::Type> =
                serde_json::from_value(original["ty"].clone()).map_err(|_| LAYOUT)?;
            if ctx.ty(ty.get())? != field.ty {
                return Err(LAYOUT.into());
            }
        }
    }
    crate::llbc_unit::check_record_traits(
        source,
        &ctx,
        source.translated.fun_decls.iter().flatten(),
    )?;
    Ok((owned, snapshot::Layout::from_source(live, &ctx.ids)?))
}

pub(crate) fn lower(
    input: &[u8],
    root: &str,
    artifacts: Option<&SourceArtifacts>,
) -> Result<CheckedUpdates> {
    let doc: Document =
        serde_json::from_slice(input).map_err(|e| format!("Aeneas live copy: {e}"))?;
    let plan = doc.live_copy;
    if plan.format != "aeneas-live-copy-v1"
        || plan.declaration != root
        || plan.body != format!("{root}_loop.body")
    {
        return Err(ENTRY.into());
    }
    let source = source_provenance::bound_source(Some(&doc.source_target), artifacts)?;
    let (ns, declaration) = public_root(&source, root, artifacts, ENTRY)?;
    check_text(&artifacts.ok_or(ENTRY)?.lean_module)?;
    let live = live_snapshot::certify(&source, declaration)?;
    let helper = nominals::function(&source, live.roles().version_declaration)?;
    let name = local_name(&source, &helper.item_meta).ok_or(ENTRY)?;
    if !nominals::closed_local(helper)
        || helper.item_meta.attr_info.public
        || plan.version != format!("{ns}.{name}")
        || source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .filter(|d| local_name(&source, &d.item_meta) == Some(name))
            .count()
            != 1
    {
        return Err(ENTRY.into());
    }
    let (owned, layout) = layout(&source, ns, &plan, &live)?;
    let id = c::FunctionId(0);
    let mut abi = c::ExternalAbi {
        roots: vec![id],
        capabilities: vec![],
    };
    let mut capabilities = vec![];
    let function = snapshot::owned(
        layout,
        plan.value,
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
