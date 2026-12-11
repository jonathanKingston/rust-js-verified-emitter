//! Check the supplemental LLBC live-effects provenance without emitting JS.
use core_ir::{ExternalEffect, ExternalType, FunctionId, PointerWidth, RecordAccess, Type, UInt};
use llbc_emit_js::compilation::compile_hosted_llbc_external;
use serde::Deserialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{env, fs, path::Path, process::ExitCode};

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Witness {
    format: String,
    target: String,
    artifacts: Artifacts,
    root: String,
    #[serde(rename = "loop")]
    loop_decl: String,
    body: String,
    record: String,
    fields: Vec<String>,
    vector_field: usize,
    element: String,
    element_fields: Vec<String>,
    raw_field: usize,
    remove: String,
    consume: String,
    host: String,
    index: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Artifacts {
    lean: Stamp,
    lean_object: Stamp,
    llbc: Stamp,
    bindings: Stamp,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Stamp {
    sha256: String,
    bytes: usize,
}

impl Stamp {
    fn check(&self, data: &[u8], label: &str) -> Result<(), String> {
        if data.len() != self.bytes || format!("{:x}", Sha256::digest(data)) != self.sha256 {
            return Err(format!(
                "drain {label} bytes differ from the source witness"
            ));
        }
        Ok(())
    }
}

fn short(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

fn read(path: &Path) -> Result<Vec<u8>, String> {
    fs::read(path).map_err(|reason| format!("reading {}: {reason}", path.display()))
}

fn source_nominals(
    input: &[u8],
    root: &str,
    vector_field: usize,
) -> Result<(String, String), String> {
    let source: Value = serde_json::from_slice(input).map_err(|error| error.to_string())?;
    let definitions = &source["translated"];
    let decls = definitions["fun_decls"]
        .as_array()
        .ok_or("drain supplemental source has no declarations")?;
    let name = |entry: &Value| {
        entry["item_meta"]["name"]
            .as_array()
            .and_then(|parts| parts.last())
            .and_then(|last| last["Ident"][0].as_str().map(str::to_owned))
    };
    let mut roots = decls
        .iter()
        .filter(|decl| name(decl).as_deref() == Some(root));
    let source_root = roots
        .next()
        .ok_or("drain supplemental source has no matching root")?;
    if roots.next().is_some() {
        return Err("drain supplemental source has multiple matching roots".into());
    }
    let declared = |id: &Value| -> Result<&Value, String> {
        let id = id
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or("drain supplemental record lacks its nominal ID")?;
        definitions["type_decls"]
            .get(id)
            .filter(|entry| entry["def_id"] == id)
            .ok_or_else(|| "drain supplemental record lacks its exact declaration".into())
    };
    let outer = declared(
        &source_root["signature"]["inputs"][0]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"],
    )?;
    let entry = declared(
        &outer["kind"]["Struct"][vector_field]["ty"]["Untagged"]["Adt"]["generics"]["types"][0]["Untagged"]
            ["Adt"]["id"],
    )?;
    Ok((
        name(outer).ok_or("drain supplemental record lacks its source name")?,
        name(entry).ok_or("drain supplemental element lacks its source name")?,
    ))
}

fn check(paths: &[&Path]) -> Result<Value, String> {
    let [witness_path, lean_path, object_path, input_path, table_path] = paths else {
        return Err("usage: aeneas-drain-provenance WITNESS LEAN OLEAN LLBC BINDINGS".into());
    };
    let witness_bytes = read(witness_path)?;
    let witness: Witness = serde_json::from_slice(&witness_bytes).map_err(|err| err.to_string())?;
    let input = read(input_path)?;
    let table = read(table_path)?;
    witness
        .artifacts
        .lean
        .check(&read(lean_path)?, "Lean source")?;
    witness
        .artifacts
        .lean_object
        .check(&read(object_path)?, "Lean object")?;
    witness.artifacts.llbc.check(&input, "LLBC")?;
    witness.artifacts.bindings.check(&table, "host binding")?;
    if witness.format != "aeneas-external-drain-v1"
        || witness.target != "live-drain-unit"
        || witness.index != 0
        || !witness.remove.ends_with(".alloc.vec.Vec.remove")
        || witness.loop_decl == witness.root
        || witness.body == witness.loop_decl
        || witness.consume == witness.host
    {
        return Err("invalid Aeneas drain witness envelope".into());
    }

    let name = short(&witness.root);
    let manifest = serde_json::to_vec(&json!({
        "roots":[name], "exports":[{"name":name,"function":0}], "boundary":"checked_rust_scalars"
    }))
    .map_err(|err| err.to_string())?;
    let (unit, targets) = compile_hosted_llbc_external(&input, &manifest, &table)?;
    let abi = targets
        .external
        .ok_or("drain supplemental source lacks the checked live ABI")?;
    let [function] = abi.roots.as_slice() else {
        return Err("drain supplemental source must have one checked root".into());
    };
    if unit.profile() != PointerWidth::Bits64
        || *function != FunctionId(0)
        || unit.exports().len() != 1
        || unit.external_abi() != Some(&abi)
    {
        return Err("drain supplemental source has the wrong checked root or target".into());
    }
    let Some((
        [
            Type::External(ExternalType::Record {
                record: root,
                access: RecordAccess::ReadWrite,
            }),
        ],
        Type::Unit,
    )) = unit.signature(*function)
    else {
        return Err("drain supplemental source lacks the original writable Unit schedule".into());
    };
    let effects: Vec<_> = abi.capabilities.iter().map(|entry| entry.effect).collect();
    use ExternalEffect::{CallU32Field, CaptureVector, LengthPositive, RemoveFirst};
    use RecordAccess::{ReadOnly, ReadWrite};
    let [
        CaptureVector {
            record: read,
            field: read_field,
            access: ReadOnly,
        },
        LengthPositive { element },
        CaptureVector {
            record: write,
            field: write_field,
            access: ReadWrite,
        },
        RemoveFirst { element: removed },
        CallU32Field {
            record: consumed,
            field: host_field,
            checked_host,
        },
    ] = effects.as_slice()
    else {
        return Err("drain supplemental source lacks the ordered live effects".into());
    };
    if read != root
        || write != root
        || read_field != write_field
        || *read_field != witness.vector_field
        || removed != element
        || consumed != element
        || *host_field != witness.raw_field
    {
        return Err("Aeneas drain fields disagree with the checked LLBC live provenance".into());
    }
    let layout_fields = |record: core_ir::RecordId| {
        unit.records()[record.0]
            .fields
            .iter()
            .map(|field| field.name.clone())
            .collect::<Vec<_>>()
    };
    let (root_name, item_name) = source_nominals(&input, name, *read_field)?;
    if layout_fields(*root) != witness.fields
        || layout_fields(*element) != witness.element_fields
        || root_name != short(&witness.record)
        || item_name != short(&witness.element)
    {
        return Err("Aeneas drain nominal layout disagrees with the checked LLBC source".into());
    }
    let binding = targets
        .imports
        .iter()
        .find(|binding| binding.capability == *checked_host)
        .ok_or("drain target has no authorized unary host binding")?;
    let host = unit
        .host_capabilities()
        .get(checked_host.0)
        .ok_or("drain target lacks its host")?;
    if host.name != short(&witness.host)
        || binding.exported_name != short(&witness.host)
        || host.parameters != [Type::UInt(UInt::U32)]
        || host.result != Type::Unit
    {
        return Err("Aeneas drain host disagrees with the original authorized binding".into());
    }
    Ok(json!({
        "kind": "checked-llbc-live-drain-provenance-v1",
        "witness_sha256": format!("{:x}", Sha256::digest(witness_bytes)),
        "root": witness.root, "record": witness.record, "element": witness.element,
        "vector_field": witness.vector_field, "raw_field": witness.raw_field,
        "host": witness.host, "host_module": binding.specifier, "host_export": binding.exported_name,
        "effects": ["capture_length_vector", "read_length", "capture_removal_vector",
            "checked_remove_zero", "read_removed_u32_and_call_authorized_host"],
    }))
}

fn main() -> ExitCode {
    let paths: Vec<_> = env::args_os().skip(1).collect();
    match check(&paths.iter().map(Path::new).collect::<Vec<_>>()) {
        Ok(result) => {
            println!("{result}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("Aeneas drain provenance refused: {error}");
            ExitCode::FAILURE
        }
    }
}
