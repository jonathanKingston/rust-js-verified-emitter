//! A functional record result describes values, but does not identify a
//! writable JS borrow or order its effects. Require the original Charon
//! declaration as an independent witness before lowering a live write.
use super::*;
use crate::{compilation::Program, llbc as l};
use serde_json::json;

const BODY: &str = "expected one nested word update or a sibling copy and replacement";
const ROOT: &str = "expected a unique mutable product in the selected extraction namespace";
const SCHEMA: &str = "functional product does not match the original Rust record";

#[derive(Debug, PartialEq)]
pub(crate) enum Update {
    Nested(Vec<usize>),
    CopyThenSet { from: usize, to: usize },
}

const WORD: c::Type = c::Type::UInt(c::UInt::U32);

fn schedule(decl: &Declaration, records: &[Record]) -> Result<(c::RecordId, Update)> {
    let [Scalar::Record { record: root }, arg] = decl.parameters.as_slice() else {
        return Err(BODY.into());
    };
    let root = c::RecordId(*root);
    if arg.core() != WORD || decl.result.core() != c::Type::Record(root) {
        return Err(BODY.into());
    }
    let ("ret", [mut_value]) = parts(&decl.body)? else {
        return Err(BODY.into());
    };
    let (mut value, mut id) = (mut_value, root.0);
    let mut path = vec![];
    let mut parent = json!(["param", 0]);
    loop {
        let ("record", [nominal, fields]) = parts(value)? else {
            return Err(BODY.into());
        };
        let layout = records.get(id).ok_or(BODY)?;
        let fields = fields.as_array().ok_or(BODY)?;
        if *nominal != id || fields.len() != layout.fields.len() || path.len() >= records.len() {
            return Err(BODY.into());
        }
        // Unchanged projections are structural evidence. Reading them again
        // from a live object would add observable getter calls.
        let mut changes = fields
            .iter()
            .enumerate()
            .filter(|(i, x)| **x != json!(["field", id, i, parent]));
        let (i, first) = changes.next().ok_or(BODY)?;
        if let Some((j, second)) = changes.next() {
            if !path.is_empty()
                || changes.next().is_some()
                || layout.fields[i].ty.core() != WORD
                || layout.fields[j].ty.core() != WORD
            {
                return Err(BODY.into());
            }
            for (to, copy, from, replace) in [(i, first, j, second), (j, second, i, first)] {
                if *replace == json!(["param", 1]) && *copy == json!(["field", id, from, parent]) {
                    return Ok((root, Update::CopyThenSet { from, to }));
                }
            }
            return Err(BODY.into());
        }
        path.push(i);
        match layout.fields[i].ty.core() {
            WORD if path.len() >= 2 && *first == json!(["param", 1]) => {
                return Ok((root, Update::Nested(path)));
            }
            c::Type::Record(child) => {
                parent = json!(["field", id, i, parent]);
                id = child.0;
                value = first;
            }
            _ => return Err(BODY.into()),
        }
    }
}

fn local_name<'a>(source: &l::Source, meta: &'a l::ItemMeta) -> Option<&'a str> {
    let [
        l::PathPart::Ident { ident: (krate, a) },
        l::PathPart::Ident { ident: (name, b) },
    ] = meta.name.as_slice()
    else {
        return None;
    };
    (krate == &source.translated.crate_name && *a == 0 && *b == 0 && !name.is_empty())
        .then_some(name)
}

struct Layouts<'a> {
    source: &'a l::Source,
    namespace: &'a str,
    records: &'a [Record],
    linked: BTreeMap<usize, l::Id>,
}

impl Layouts<'_> {
    fn link(&mut self, id: usize, ty: &Value) -> Result<()> {
        let (rust, fields) =
            crate::scalar_core::dispatch_prefix::nominals::product(self.source, ty)?;
        if let Some(previous) = self.linked.get(&id) {
            return if *previous == rust.def_id {
                Ok(())
            } else {
                Err(SCHEMA.into())
            };
        }
        let layout = self.records.get(id).ok_or(SCHEMA)?;
        let name = local_name(self.source, &rust.item_meta).ok_or(SCHEMA)?;
        if layout.name != format!("{}.{name}", self.namespace)
            || rust.item_meta.opacity != "Transparent"
            || !rust.item_meta.attr_info.public
            || !std::ptr::eq(
                self.source
                    .translated
                    .type_decls
                    .get(rust.def_id)
                    .and_then(Option::as_ref)
                    .ok_or(SCHEMA)?,
                rust,
            )
            || self
                .source
                .translated
                .type_decls
                .iter()
                .flatten()
                .filter(|t| local_name(self.source, &t.item_meta) == Some(name))
                .count()
                != 1
            || layout.fields.len() != fields.len()
            || fields.is_empty()
        {
            return Err(SCHEMA.into());
        }
        self.linked.insert(id, rust.def_id);
        for (field, actual) in layout.fields.iter().zip(fields) {
            if actual["name"] != field.name
                || actual["is_positional"] != false
                || actual["attr_info"]["public"] != true
            {
                return Err(SCHEMA.into());
            }
            match field.ty.core() {
                WORD if actual["ty"]
                    == json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}) => {}
                c::Type::Record(child) => self.link(child.0, &actual["ty"])?,
                _ => return Err(SCHEMA.into()),
            }
        }
        Ok(())
    }
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<(Program, Vec<c::HostCapability>, c::ExternalAbi)> {
    let doc = document(input)?;
    if roots.is_empty()
        || roots.len() > 256
        || doc.records.len() > 256
        || !doc.enums.is_empty()
        || !doc.hosts.is_empty()
        || doc.functions.iter().map(|d| &d.name).ne(roots)
    {
        return Err(ROOT.into());
    }
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    if source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .any(|d| d.item_meta.is_extern)
    {
        return Err("standalone updates require an unhosted source".into());
    }
    let (namespace, _) = roots[0]
        .split_once('.')
        .filter(|(n, _)| !n.is_empty())
        .ok_or(ROOT)?;
    let mut schemas = Layouts {
        source: &source,
        namespace,
        records: &doc.records,
        linked: BTreeMap::new(),
    };
    let mut selected = vec![];
    for decl in &doc.functions {
        let (ns, name) = decl.name.split_once('.').ok_or(ROOT)?;
        if namespace != ns || name.contains('.') {
            return Err(ROOT.into());
        }
        let mut matches = source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .filter(|d| local_name(&source, &d.item_meta) == Some(name));
        let d = matches.next().ok_or(ROOT)?;
        if matches.next().is_some()
            || !std::ptr::eq(
                source
                    .translated
                    .fun_decls
                    .get(d.def_id)
                    .and_then(Option::as_ref)
                    .ok_or(ROOT)?,
                d,
            )
        {
            return Err(ROOT.into());
        }
        let (root, update) = schedule(decl, &doc.records)?;
        let arg = &d.body["Structured"]["locals"]["locals"][1]["ty"]["Untagged"]["Ref"][1];
        schemas.link(root.0, arg)?;
        selected.push((d, root, update));
    }
    if schemas.linked.len() != doc.records.len() {
        return Err(SCHEMA.into());
    }
    let pure = lower_scalar_document(doc, roots, Features::BoundScalar)?;
    let records = pure.records;
    c::CompilationUnit::validate_with_records(
        pure.functions,
        roots
            .iter()
            .enumerate()
            .map(|(i, name)| c::Export {
                name: name.clone(),
                function: c::FunctionId(i),
            })
            .collect(),
        c::Boundary::CheckedRustScalars,
        c::PointerWidth::Bits64,
        records.clone(),
    )
    .map_err(|e| format!("functional record update: {e}"))?;
    let mut functions = vec![];
    let mut capabilities = vec![];
    let mut abi = c::ExternalAbi {
        roots: vec![],
        capabilities: vec![],
    };
    for (decl, root, update) in selected {
        let function = c::FunctionId(functions.len());
        abi.roots.push(function);
        let mut effects = crate::external_core::Effects {
            function,
            capabilities: &mut capabilities,
            abi: &mut abi,
        };
        functions.push(crate::llbc_unit::witness_record_update(
            &source,
            decl,
            root,
            &records,
            update,
            &mut effects,
        )?);
    }
    Ok((
        Program {
            functions,
            records,
            enums: vec![],
        },
        capabilities,
        abi,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parsed(body: Value) -> Result<Update> {
        let records: Vec<Record> = serde_json::from_value(json!([
            {"name":"View","fields":[{"name":"child","ty":{"record":1}},{"name":"tag","ty":"u32"}]},
            {"name":"Point","fields":[{"name":"x","ty":"u32"},{"name":"y","ty":"u32"}]}
        ]))
        .unwrap();
        let ty = json!({"record":body[1]});
        let decl = serde_json::from_value(
            json!({"name":"selected","parameters":[ty,"u32"],"result":ty,"body":["ret",body]}),
        )
        .unwrap();
        schedule(&decl, &records).map(|(_, op)| op)
    }

    #[test]
    fn unchanged_siblings_are_projections_of_the_original_parent() {
        let path = json!(["field", 0, 0, ["param", 0]]);
        let updated = json!([
            "record",
            0,
            [
                ["record", 1, [["param", 1], ["field", 1, 1, path]]],
                ["field", 0, 1, ["param", 0]]
            ]
        ]);
        assert_eq!(parsed(updated.clone()).unwrap(), Update::Nested(vec![0, 0]));
        let mut wrong = updated.clone();
        wrong[2][0][2][1][3][2] = json!(1);
        assert!(parsed(wrong).is_err());
        let mut extra = updated;
        extra[2][1] = json!(["param", 1]);
        assert!(parsed(extra).is_err());
    }

    #[test]
    fn old_sibling_must_be_the_one_being_replaced() {
        let old = json!(["field", 1, 1, ["param", 0]]);
        let replace = json!(["param", 1]);
        assert_eq!(
            parsed(json!(["record", 1, [old, replace]])).unwrap(),
            Update::CopyThenSet { from: 1, to: 0 }
        );
        assert!(parsed(json!(["record", 1, [replace, old]])).is_err());
        assert!(parsed(json!(["record", 1, [replace, replace]])).is_err());
        assert!(
            parsed(json!([
                "record",
                1,
                [["field", 1, 0, ["param", 0]], replace]
            ]))
            .is_err()
        );
    }
}
