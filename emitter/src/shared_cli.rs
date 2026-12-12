//! Opt-in production bindings adapter. This module uses the shared library
//! only. The default printer and its declaration generator live in main.rs.
use core_ir::{Type, UInt};
use llbc_emit_js::{compilation, declarations, llbc};
use serde::{Deserialize, Deserializer, de};
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fs::{self, File},
    io::Write,
    path::{Path, PathBuf},
};

type Result<T> = std::result::Result<T, String>;
type Imports = BTreeMap<String, (String, String)>;

// A repeated symbol must not replace the first binding during JSON decoding.
fn unique<'de, D: Deserializer<'de>, T: Deserialize<'de>>(
    deserializer: D,
) -> std::result::Result<BTreeMap<String, T>, D::Error> {
    struct Symbols<T>(std::marker::PhantomData<T>);
    impl<'de, T: Deserialize<'de>> de::Visitor<'de> for Symbols<T> {
        type Value = BTreeMap<String, T>;
        fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            f.write_str("a table of unique symbols")
        }
        fn visit_map<M: de::MapAccess<'de>>(
            self,
            mut map: M,
        ) -> std::result::Result<Self::Value, M::Error> {
            let mut symbols = BTreeMap::new();
            while let Some((name, binding)) = map.next_entry()? {
                if symbols.insert(name, binding).is_some() {
                    return Err(de::Error::custom("duplicate binding symbol"));
                }
            }
            Ok(symbols)
        }
    }
    deserializer.deserialize_map(Symbols(std::marker::PhantomData))
}

fn selection<'de, D: Deserializer<'de>>(
    d: D,
) -> std::result::Result<Option<Vec<String>>, D::Error> {
    Vec::deserialize(d).map(Some)
}

// Unimplemented options (including callback_state, host_signatures and
// scalar_core_root) are errors even when the selected functions seem trivial.
#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Bindings {
    #[serde(deserialize_with = "unique")]
    exports: BTreeMap<String, String>,
    #[serde(deserialize_with = "unique")]
    imports: Imports,
    #[serde(deserialize_with = "selection")]
    export_only: Option<Vec<String>>,
    owned_collections: bool,
    checked_add_only: bool,
    readable_locals: bool,
    compact_locals: bool,
}

fn read(path: &Path) -> Result<Vec<u8>> {
    fs::read(path).map_err(|err| format!("{}: {err}", path.display()))
}

fn identifier(name: &str) -> bool {
    name.starts_with(|c: char| c == '_' || c.is_ascii_alphabetic())
        && name.bytes().all(|c| c == b'_' || c.is_ascii_alphanumeric())
}

fn manifest(
    source: &llbc::Source,
    bindings: &mut Bindings,
    public: &mut BTreeSet<String>,
) -> Result<(String, bool)> {
    let mut selected = bindings
        .export_only
        .take()
        .map(|names| {
            let set: BTreeSet<_> = names.iter().cloned().collect();
            if set.is_empty() || set.len() != names.len() {
                return Err("empty or duplicate export_only selection");
            }
            Ok(set)
        })
        .transpose()?;
    let mut roots = vec![];
    let mut exports = vec![];
    let mut names = BTreeSet::new();
    let mut hosted = false;
    for (index, item) in source.translated.fun_decls.iter().enumerate() {
        let Some(decl) = item else { continue };
        let meta = &decl.item_meta;
        if decl.def_id != index {
            return Err("inconsistent LLBC function identity".into());
        }
        hosted |= meta.is_extern;
        if !meta.is_local || meta.is_extern || !meta.attr_info.public || decl.src != "Normal" {
            continue;
        }
        let [
            llbc::PathPart::Ident { ident: (owner, x) },
            llbc::PathPart::Ident { ident: (name, y) },
        ] = meta.name.as_slice()
        else {
            return Err("expected crate-level public root".into());
        };
        if owner != &source.translated.crate_name || x != 0 || y != 0 || !identifier(name) {
            return Err("invalid public root identity".into());
        }
        if !public.insert(name.clone()) {
            return Err("ambiguous public root".into());
        }
        if selected.as_mut().is_some_and(|set| !set.remove(name)) {
            continue;
        }
        let export = bindings
            .exports
            .remove(name)
            .unwrap_or_else(|| name.clone());
        if !identifier(&export) || !names.insert(export.clone()) {
            return Err("invalid or duplicate JS export".into());
        }
        exports.push(json!({"name":export,"function":roots.len()}));
        roots.push(name);
    }
    if roots.is_empty() || selected.is_some_and(|set| !set.is_empty()) {
        return Err("missing public selection".into());
    }
    let manifest =
        json!({"roots":roots,"exports":exports,"boundary":"checked_rust_scalars"}).to_string();
    Ok((manifest, hosted))
}

fn compile(
    input: &[u8],
    bindings: &mut Bindings,
    authority: &mut Option<Vec<u8>>,
    public: &mut BTreeSet<String>,
) -> Result<(String, String)> {
    let source: llbc::Source =
        serde_json::from_slice(input).map_err(|err| format!("LLBC JSON: {err}"))?;
    let (manifest, hosted) = manifest(&source, bindings, public)?;
    let (unit, mappings) = if hosted {
        let policy = authority
            .take()
            .ok_or("explicit checked host authority required")?;
        // Only the reviewed static-text resolver authorizes renamed imports.
        // It checks the exact *original* policy bytes and source declarations.
        let table: serde_json::Value =
            serde_json::from_slice(&policy).map_err(|_| "invalid host policy")?;
        if !table["static_text_crate"].is_string() || table["imports"] != json!(bindings.imports) {
            return Err("production imports disagree with static-text authority".into());
        }
        let checked = compilation::compile_hosted_llbc(input, manifest.as_bytes(), &policy)?;
        for capability in checked.0.host_capabilities() {
            bindings
                .imports
                .remove(&capability.name)
                .ok_or("unbound host capability")?;
        }
        checked
    } else {
        (
            compilation::compile("llbc", input, manifest.as_bytes())?,
            vec![],
        )
    };
    // Keep the opt-in surface inside the existing declaration intersection.
    let scalar = |ty| matches!(ty, Type::UInt(UInt::U32) | Type::Bool);
    for export in unit.exports() {
        let ir = unit.functions()[export.function.0].ir();
        if ir
            .parameters
            .iter()
            .any(|&t| !scalar(t) && t != Type::ByteSlice)
            || !(scalar(ir.result)
                || ir.result == Type::Unit
                || matches!(ir.result, Type::Record(_)))
        {
            return Err("unsupported shared public signature".into());
        }
    }
    if unit.records().iter().flat_map(|r| &r.fields).any(|f| {
        f.name == "__proto__"
            || !identifier(&f.name)
            || !(scalar(f.ty) || (bindings.owned_collections && matches!(f.ty, Type::Record(_))))
    }) {
        return Err("unsupported shared record layout".into());
    }
    let imports = mappings
        .iter()
        .map(|m| backend_js::HostImport {
            capability: m.capability,
            specifier: &m.specifier,
            exported_name: &m.exported_name,
        })
        .collect::<Vec<_>>();
    let module = backend_js::lower_unit_with_checked_text_imports(&unit, &imports)
        .map_err(|err| err.to_string())?;
    Ok((module.source().to_owned(), declarations::emit(&unit)?))
}

// Never truncate a caller's file. Roll back our own files on ordinary I/O
// errors. This is not crash-atomic publication across directories.
fn write_new(files: &[(PathBuf, String)]) -> Result<()> {
    let mut created = vec![];
    for (path, contents) in files {
        let written = File::create_new(path).and_then(|mut file| {
            created.push(path);
            file.write_all(contents.as_bytes())
        });
        if let Err(err) = written {
            let mut error = format!("{}: {err}", path.display());
            for file in created {
                if let Err(err) = fs::remove_file(file) {
                    error.push_str(&format!("; cleanup {}: {err}", file.display()));
                }
            }
            return Err(error);
        }
    }
    Ok(())
}

pub fn run(args: &[OsString]) -> Result<()> {
    let usage = "usage: llbc-emit-js --shared INPUT.llbc OUTPUT.mjs BINDINGS.json [--with INPUT.llbc OUTPUT.mjs] [--host-bindings POLICY.json]";
    let [input, output, config, options @ ..] = args else {
        return Err(usage.into());
    };
    let mut jobs = vec![(input, output)];
    let mut options = options;
    if let [flag, input, output, rest @ ..] = options
        && flag == "--with"
    {
        jobs.push((input, output));
        options = rest;
    }
    let mut policy = match options {
        [] => None,
        [flag, path] if flag == "--host-bindings" => Some(read(Path::new(path))?),
        _ => return Err(usage.into()),
    };
    let bytes = read(Path::new(config))?;
    // Serde's derived struct deserializer would also accept positional arrays.
    if bytes.iter().find(|b| !b.is_ascii_whitespace()) != Some(&b'{') {
        return Err("expected bindings object".into());
    }
    let mut bindings: Bindings =
        serde_json::from_slice(&bytes).map_err(|err| format!("shared bindings JSON: {err}"))?;
    if bindings.checked_add_only || bindings.readable_locals || bindings.compact_locals {
        return Err("unsupported shared output profile".into());
    }
    if jobs.len() > 1 && bindings.export_only.is_some() {
        return Err("export_only requires a single module".into());
    }
    let mut files = vec![];
    let mut public = BTreeSet::new();
    for (input, output) in jobs {
        let output = PathBuf::from(output);
        if output.extension().is_none_or(|s| s != "mjs") {
            return Err("expected .mjs output".into());
        }
        let (js, types) = compile(
            &read(Path::new(input))?,
            &mut bindings,
            &mut policy,
            &mut public,
        )?;
        files.push((output.with_extension("d.mts"), types));
        files.push((output, js));
    }
    if !bindings.exports.is_empty() || !bindings.imports.is_empty() || policy.is_some() {
        return Err("unused shared rename, import or host authority".into());
    }
    write_new(&files)
}
