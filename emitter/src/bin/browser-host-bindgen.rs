//! Generates the JS ABI boundary for a Rust browser controller. No raw JS
//! expressions are accepted. Browser access is explicit in the manifest.
use serde::Deserialize;
use serde_json::Value;
use std::{collections::BTreeMap, env, fmt::Write, fs, path::Path};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    core: String,
    entry: String,
    #[serde(default)]
    exports: Vec<String>,
    #[serde(default)]
    modules: BTreeMap<String, Module>,
    bindings: BTreeMap<String, Binding>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Module {
    path: String,
    export: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Binding {
    args: Arguments,
    #[serde(default)]
    result: ResultType,
    #[serde(default)]
    guarded: bool,
    op: Op,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Arguments {
    Arity(u8),
    Typed(Vec<RustArgument>),
}

impl Binding {
    // Byte inputs are only allowed on this single, synchronous copy operation.
    // In particular they cannot be forwarded to a slot or callback.
    fn check_byte_args(&self) -> Result<(), String> {
        use RustArgument::{Bytes, U32};
        if matches!(self.op, Op::CopyRgba) {
            if !self.guarded
                || !matches!(self.result, ResultType::Bool)
                || !matches!(&self.args, Arguments::Typed(args) if matches!(args.as_slice(), [U32, Bytes]))
            {
                return Err("copy_rgba needs guarded (u32, &[u8]) -> bool".into());
            }
        } else if matches!(&self.args, Arguments::Typed(args) if args.iter().any(|ty| matches!(ty, Bytes)))
        {
            return Err("borrowed bytes require a synchronous copy operation".into());
        }
        Ok(())
    }
}

impl Arguments {
    fn arity(&self) -> Result<u8, String> {
        match self {
            Self::Arity(n) => Ok(*n),
            Self::Typed(types) => u8::try_from(types.len())
                .map_err(|_| "a binding can have at most 255 arguments".into()),
        }
    }
}

#[derive(Clone, Copy, Deserialize)]
enum RustArgument {
    #[serde(rename = "u32")]
    U32,
    #[serde(rename = "bool")]
    Bool,
    #[serde(rename = "f64")]
    F64,
    #[serde(rename = "&str")]
    Str,
    #[serde(rename = "&[u8]")]
    Bytes,
}

impl RustArgument {
    fn keyword(self) -> &'static str {
        match self {
            Self::U32 => "u32",
            Self::Bool => "bool",
            Self::F64 => "f64",
            Self::Str => "&str",
            Self::Bytes => "&[u8]",
        }
    }
}

#[derive(Clone, Copy, Default, Deserialize)]
#[serde(rename_all = "snake_case")]
enum ResultType {
    #[default]
    Void,
    Handle,
    Word,
    Bool,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum Expr {
    Array(Vec<Expr>),
    Arg(u8),
    Handle(u8),
    Global(String),
    Module(String),
    Literal(Value),
    Member(Box<Expr>, String),
    Index(Box<Expr>, u8),
    Call {
        on: Box<Expr>,
        method: String,
        args: Vec<Expr>,
    },
    Apply {
        target: Box<Expr>,
        args: Vec<Expr>,
    },
    Construct {
        target: Box<Expr>,
        args: Vec<Expr>,
    },
    Equal(Box<Expr>, Box<Expr>),
    IsFunction(Box<Expr>),
    Slot(u8),
    SlotArg(u8),
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum Op {
    Read(Expr),
    CopyRgba,
    // Distinguish a successful void method (undefined) from a caught exception.
    TryCall(Expr),
    DownloadPng {
        callback: String,
    },
    Set {
        on: Expr,
        key: String,
        value: Expr,
    },
    Store {
        slot: u8,
        value: Expr,
    },
    StoreArg {
        key: u8,
        value: Expr,
    },
    IgnorePromise(Expr),
    Release(u8),
    Listen {
        on: Expr,
        event: String,
        callback: String,
        args: Vec<Expr>,
        once: bool,
    },
    Unlisten(u8),
    Frame {
        callback: String,
        args: Vec<Expr>,
    },
    Promise {
        value: Expr,
        ok: String,
        err: String,
        args: Vec<Expr>,
        retain_result: bool,
    },
}

fn quoted(s: &str) -> String {
    serde_json::to_string(s).expect("string serialization")
}

fn name(s: &str) -> Result<&str, String> {
    let mut chars = s.bytes();
    if chars
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && chars.all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && !matches!(
            s,
            "__proto__" | "prototype" | "constructor" | "eval" | "Function"
        )
    {
        Ok(s)
    } else {
        Err(format!("invalid binding name: {s:?}"))
    }
}

fn module_path(s: &str) -> Result<String, String> {
    let Some(tail) = s.strip_prefix("./") else {
        return Err("expected adjacent module path".into());
    };
    if tail.is_empty()
        || !tail.ends_with(".mjs")
        || tail.split('/').any(|part| {
            part.is_empty()
                || part.starts_with('.')
                || !part
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))
        })
    {
        return Err(format!("invalid module path: {s:?}"));
    }
    Ok(quoted(s))
}

fn arg(i: u8, n: u8) -> Result<String, String> {
    if i >= n {
        return Err(format!("argument {i} outside binding arity {n}"));
    }
    Ok(format!("a{i}"))
}

fn slot(i: u8) -> Result<u8, String> {
    if i >= 64 {
        return Err(format!("slot {i} outside 64-word state"));
    }
    Ok(i)
}

fn validate_literal(value: &Value) -> Result<(), String> {
    match value {
        Value::Object(map) => {
            for (k, v) in map {
                name(k)?;
                validate_literal(v)?;
            }
        }
        Value::Array(values) => {
            for v in values {
                validate_literal(v)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn args(a: &[Expr], n: u8, m: &Manifest) -> Result<String, String> {
    Ok(a.iter()
        .map(|e| expr(e, n, m))
        .collect::<Result<Vec<_>, _>>()?
        .join(", "))
}

fn expr(e: &Expr, n: u8, m: &Manifest) -> Result<String, String> {
    Ok(match e {
        Expr::Array(a) => format!("[{}]", args(a, n, m)?),
        Expr::Arg(i) => arg(*i, n)?,
        Expr::Handle(i) => format!("object({})", arg(*i, n)?),
        Expr::Global(k) => {
            if !matches!(
                k.as_str(),
                "window" | "document" | "navigator" | "AudioContext" | "MediaStream"
            ) {
                return Err(format!("browser global is not supported: {k:?}"));
            }
            format!("globalThis[{}]", quoted(k))
        }
        Expr::Module(k) => {
            if !m.modules.contains_key(k) {
                return Err(format!("unknown module alias: {k:?}"));
            }
            format!("module_{}", name(k)?)
        }
        Expr::Literal(v) => {
            validate_literal(v)?;
            serde_json::to_string(v).map_err(|e| e.to_string())?
        }
        Expr::Member(on, k) => format!("({})?.[{}]", expr(on, n, m)?, quoted(name(k)?)),
        Expr::Index(on, i) => format!("({})?.[{}]", expr(on, n, m)?, arg(*i, n)?),
        Expr::Call {
            on,
            method,
            args: a,
        } => format!(
            "({})[{}]({})",
            expr(on, n, m)?,
            quoted(name(method)?),
            args(a, n, m)?
        ),
        Expr::Apply { target, args: a } => format!("({})({})", expr(target, n, m)?, args(a, n, m)?),
        Expr::Construct { target, args: a } => {
            format!("new ({})({})", expr(target, n, m)?, args(a, n, m)?)
        }
        Expr::Equal(l, r) => format!("(({}) === ({}))", expr(l, n, m)?, expr(r, n, m)?),
        Expr::IsFunction(v) => format!("(typeof ({}) === 'function')", expr(v, n, m)?),
        Expr::Slot(i) => format!("words[{}]", slot(*i)?),
        Expr::SlotArg(i) => format!("words[{}]", arg(*i, n)?),
    })
}

const RUNTIME: &str = r#"const words = new Uint32Array(64);
const held = new Map();
let next = 1;
function keep(value) {
  if (value == null) return 0;
  // Never reuse a handle: a stale callback must not address a new object.
  if (next > 0xffffffff) throw new RangeError("browser handle space exhausted");
  const id = next++;
  held.set(id, value);
  return id;
}
function object(id) {
  return held.get(id);
}
"#;

// Browser-owned lifetime. Keep the URL through the click's default action.
// Each save has independent cleanup, including while toBlob is still pending.
const DOWNLOAD_PNG: &str = r#"function downloadPng(id, filename, token, report) {
  let active = true, url, timer;
  function dispose() {
    if (!active) return;
    active = false;
    globalThis.removeEventListener("pagehide", dispose);
    if (timer !== undefined) globalThis.clearTimeout(timer);
    if (url !== undefined) URL.revokeObjectURL(url);
  }
  function fail() {
    if (!active) return;
    dispose();
    report(token, false);
  }
  function encoded(blob) {
    if (!active || url !== undefined) return;
    if (!blob || blob.type !== "image/png") return fail();
    try {
      const link = document.createElement("a");
      url = URL.createObjectURL(blob);
      link.href = url;
      link.download = filename;
      timer = globalThis.setTimeout(dispose, 1500);
      link.click();
    } catch {
      return fail();
    }
    if (active) report(token, true);
  }
  const canvas = document.getElementById(id);
  if (!(canvas instanceof HTMLCanvasElement) || !/^[A-Za-z0-9][A-Za-z0-9_-]{0,119}\.png$/.test(filename)) {
    report(token, false);
    return;
  }
  globalThis.addEventListener("pagehide", dispose);
  try {
    canvas.toBlob(encoded, "image/png");
  } catch {
    fail();
  }
}
"#;

fn generate(m: &Manifest) -> Result<String, String> {
    let mut out = String::from("// Generated by Vetch browser-host-bindgen. Do not edit.\n");
    writeln!(out, "import * as core from {};", module_path(&m.core)?).unwrap();
    for (alias, m) in &m.modules {
        writeln!(
            out,
            "import {{ {} as module_{} }} from {};",
            name(&m.export)?,
            name(alias)?,
            module_path(&m.path)?
        )
        .unwrap();
    }
    out.push_str(RUNTIME);
    if m.bindings
        .values()
        .any(|b| matches!(b.op, Op::DownloadPng { .. }))
    {
        out.push_str(DOWNLOAD_PNG);
    }
    for (symbol, b) in &m.bindings {
        let n = b.args.arity()?;
        if n > 16 {
            return Err("browser bindings support at most 16 arguments".into());
        }
        b.check_byte_args()?;
        let expr = |e: &Expr| expr(e, n, m);
        let op = match &b.op {
            Op::DownloadPng { callback } if !b.guarded && matches!(b.result, ResultType::Void) => {
                use RustArgument::{Str, U32};
                if !matches!(&b.args, Arguments::Typed(types) if matches!(types.as_slice(), [Str, Str, U32]))
                {
                    return Err("download_png requires a canvas ID, filename and u32 token".into());
                }
                format!("downloadPng(a0, a1, a2, core.{});", name(callback)?)
            }
            Op::CopyRgba => {
                // Do not retain the caller's slice or expose a view after return.
                concat!(
                    "const dst = object(a0)?.data; ",
                    "if (!(dst instanceof Uint8ClampedArray) || !ArrayBuffer.isView(a1) ",
                    "|| !(a1 instanceof Uint8Array) || Object.hasOwn(a1, 'length') ",
                    "|| !dst.length || dst.length !== a1.length) return false; ",
                    "dst.set(a1); return true;"
                )
                .into()
            }
            Op::Read(v) => {
                let v = expr(v)?;
                match b.result {
                    ResultType::Void => format!("{v};"),
                    ResultType::Handle => format!("return keep({v});"),
                    ResultType::Word => format!("return ({v}) >>> 0;"),
                    ResultType::Bool => format!("return Boolean({v});"),
                }
            }
            Op::TryCall(call @ Expr::Call { .. })
                if b.guarded && matches!(b.result, ResultType::Bool) =>
            {
                format!("{}; return true;", expr(call)?)
            }
            Op::Set { on, key, value } if matches!(b.result, ResultType::Void) => format!(
                "({})[{}] = {};",
                expr(on)?,
                quoted(name(key)?),
                expr(value)?
            ),
            Op::Store { slot: i, value } if matches!(b.result, ResultType::Void) => {
                format!("words[{}] = {};", slot(*i)?, expr(value)?)
            }
            Op::StoreArg { key, value } if matches!(b.result, ResultType::Void) => {
                format!("words[{}] = {};", arg(*key, n)?, expr(value)?)
            }
            Op::IgnorePromise(value) if matches!(b.result, ResultType::Void) => {
                format!("void Promise.resolve({}).catch(() => {{}});", expr(value)?)
            }
            Op::Release(i) if matches!(b.result, ResultType::Void) => {
                format!("held.delete({});", arg(*i, n)?)
            }
            Op::Listen {
                on,
                event,
                callback,
                args: a,
                once,
            } if matches!(b.result, ResultType::Handle) => {
                let args = args(a, n, m)?;
                if event.is_empty() {
                    return Err("empty event name".into());
                }
                format!(
                    "const target = {}; const event = {}; const values = [{args}]; const run = () => core.{}(...values); target.addEventListener(event, run, {{once:{once}}}); return keep(() => target.removeEventListener(event, run));",
                    expr(on)?,
                    quoted(event),
                    name(callback)?
                )
            }
            Op::Unlisten(i) if matches!(b.result, ResultType::Void) => {
                let handle = arg(*i, n)?;
                format!(
                    "const remove = object({handle}); held.delete({handle}); if (remove) remove();"
                )
            }
            Op::Frame { callback, args: a } if matches!(b.result, ResultType::Void) => {
                let args = args(a, n, m)?;
                format!(
                    "const values = [{args}]; globalThis.requestAnimationFrame(() => core.{}(...values));",
                    name(callback)?
                )
            }
            Op::Promise {
                value,
                ok,
                err,
                args: a,
                retain_result,
            } if matches!(b.result, ResultType::Void) && !b.guarded => {
                let args = args(a, n, m)?;
                let result = if *retain_result { ", keep(result)" } else { "" };
                format!(
                    "const values = [{args}]; let promise; try {{ promise = {}; }} catch (error) {{ core.{}(...values, keep(error)); return; }} Promise.resolve(promise).then(result => core.{}(...values{result}), error => core.{}(...values, keep(error)));",
                    expr(value)?,
                    name(err)?,
                    name(ok)?,
                    name(err)?
                )
            }
            _ => {
                return Err(format!(
                    "unsupported result or guard for binding {symbol:?}"
                ));
            }
        };
        let formals = (0..n)
            .map(|i| format!("a{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let symbol = name(symbol)?;
        if b.guarded {
            let fallback = match b.result {
                ResultType::Void => "",
                ResultType::Bool => " false",
                _ => " 0",
            };
            writeln!(out,"export function binding_{symbol}({formals}) {{ try {{ {op} }} catch {{ return{fallback}; }} }}").unwrap();
        } else {
            writeln!(
                out,
                "export function binding_{symbol}({formals}) {{ {op} }}"
            )
            .unwrap();
        }
    }
    writeln!(out, "core.{}();", name(&m.entry)?).unwrap();
    Ok(out)
}

fn run(input: &Path, output: &Path) -> Result<(), String> {
    let m = fs::read_to_string(input).map_err(|e| e.to_string())?;
    let m = serde_json::from_str(&m).map_err(|e| e.to_string())?;
    fs::write(output, generate(&m)?).map_err(|e| e.to_string())
}

fn rust_declarations(m: &Manifest) -> Result<String, String> {
    // This is an import table, not a native implementation. Vetch links these
    // symbols to the host module generated from the same manifest.
    let mut out = String::from(
        "// Generated by Vetch from the browser binding manifest. Do not edit.\n\
         // Imported browser operations; no native implementation is linked.\n\
         #[allow(unsafe_code)]\n\
         unsafe extern \"Rust\" {\n",
    );
    for (symbol, binding) in &m.bindings {
        binding.check_byte_args()?;
        name(symbol)?;
        syn::parse_str::<syn::Ident>(symbol)
            .map_err(|_| format!("invalid Rust binding identifier: {symbol:?}"))?;
        binding.args.arity()?;
        let Arguments::Typed(types) = &binding.args else {
            return Err(format!(
                "Rust binding {symbol:?} needs a list of argument types"
            ));
        };
        let params = types
            .iter()
            .enumerate()
            .map(|(i, ty)| format!("a{i}: {}", ty.keyword()))
            .collect::<Vec<_>>()
            .join(", ");
        let ret = match binding.result {
            ResultType::Void => "",
            ResultType::Handle | ResultType::Word => " -> u32",
            ResultType::Bool => " -> bool",
        };
        writeln!(out, "    pub safe fn {symbol}({params}){ret};").unwrap();
    }
    out.push_str("}\n");
    Ok(out)
}

fn emit_rust_declarations(input: &Path, output: &Path) -> Result<(), String> {
    let m = fs::read_to_string(input).map_err(|e| e.to_string())?;
    let m = serde_json::from_str(&m).map_err(|e| e.to_string())?;
    fs::write(output, rust_declarations(&m)?).map_err(|e| e.to_string())
}

fn callback_calls(m: &Manifest) -> impl Iterator<Item = (&str, usize)> {
    std::iter::once((m.entry.as_str(), 0)).chain(m.bindings.values().flat_map(|binding| {
        match &binding.op {
            Op::DownloadPng { callback } => [Some((callback.as_str(), 2)), None],
            Op::Listen { callback, args, .. } | Op::Frame { callback, args } => {
                [Some((callback.as_str(), args.len())), None]
            }
            Op::Promise {
                ok,
                err,
                args,
                retain_result,
                ..
            } => [
                Some((ok.as_str(), args.len() + usize::from(*retain_result))),
                Some((err.as_str(), args.len() + 1)),
            ],
            _ => [None, None],
        }
        .into_iter()
        .flatten()
    }))
}

fn check_callback_arities(m: &Manifest, actual: &BTreeMap<String, usize>) -> Result<(), String> {
    for (name, forwarded) in callback_calls(m) {
        match actual.get(name) {
            None => {
                return Err(format!(
                    "browser callback {name:?} is not an emitted Rust export"
                ));
            }
            Some(expected) if *expected != forwarded => {
                return Err(format!(
                    "browser callback {name:?} forwards {forwarded} argument(s) but its Rust export takes {expected}"
                ));
            }
            _ => {}
        }
    }
    Ok(())
}

fn check_files(input: &Path, exports: &Path) -> Result<(), String> {
    let read =
        |path: &Path| fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()));
    let m = serde_json::from_str(&read(input)?).map_err(|e| e.to_string())?;
    let actual = serde_json::from_str(&read(exports)?).map_err(|e| e.to_string())?;
    check_callback_arities(&m, &actual)
}

fn compiler_bindings(input: &Path, output: &Path, host: &str) -> Result<(), String> {
    let m: Manifest = serde_json::from_str(&fs::read_to_string(input).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?;
    let host = format!("./{host}");
    module_path(&host)?;
    if !m.exports.iter().any(|e| e == &m.entry) {
        return Err("entry must be an emitted Rust export".into());
    }
    let mut names = std::collections::BTreeSet::new();
    for export in &m.exports {
        if !names.insert(name(export)?) {
            return Err(format!("duplicate Rust export {export:?}"));
        }
    }
    let mut imports = BTreeMap::new();
    for (symbol, binding) in &m.bindings {
        binding.check_byte_args()?;
        let callbacks: Vec<&str> = match &binding.op {
            Op::DownloadPng { callback }
            | Op::Listen { callback, .. }
            | Op::Frame { callback, .. } => vec![callback],
            Op::Promise { ok, err, .. } => vec![ok, err],
            _ => vec![],
        };
        for callback in callbacks {
            if !names.contains(callback) {
                return Err(format!(
                    "callback is not an emitted Rust export: {callback:?}"
                ));
            }
        }
        imports.insert(
            name(symbol)?,
            [&host[..], &format!("binding_{symbol}")].map(str::to_owned),
        );
    }
    let mut bindings =
        serde_json::json!({"export_only":m.exports,"imports":imports,"stable_host_imports":true});
    let copies: Vec<_> = m
        .bindings
        .iter()
        .filter(|(_, b)| matches!(b.op, Op::CopyRgba))
        .map(|(symbol, _)| symbol)
        .collect();
    if !copies.is_empty() {
        bindings["byte_copy_imports"] = serde_json::json!(copies);
    }
    fs::write(
        output,
        serde_json::to_vec_pretty(&bindings).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())
}

fn main() {
    let args = env::args_os().skip(1).collect::<Vec<_>>();
    let result = match &args[..] {
        [input, output] => run(Path::new(input), Path::new(output)),
        [input, flag, output] if flag == "--rust-declarations" => {
            emit_rust_declarations(Path::new(input), Path::new(output))
        }
        [input, flag, exports] if flag == "--check-exports" => {
            check_files(Path::new(input), Path::new(exports))
        }
        [input, flag, output, host] if flag == "--bindings" => {
            compiler_bindings(Path::new(input), Path::new(output), &host.to_string_lossy())
        }
        _ => {
            eprintln!(
                "usage: browser-host-bindgen MANIFEST.json OUTPUT.mjs | MANIFEST.json --bindings OUTPUT.json HOST.mjs | MANIFEST.json --check-exports ARITIES.json | MANIFEST.json --rust-declarations OUTPUT.rs"
            );
            std::process::exit(2);
        }
    };
    if let Err(e) = result {
        eprintln!("browser binding generation failed: {e}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn rejects_nonlocal_modules_source_fragments_and_bad_slots() {
        for input in [
            r#"{"core":"https://x.test/core.mjs","entry":"mount","bindings":{}}"#,
            r#"{"core":"./../core.mjs","entry":"mount","bindings":{}}"#,
            r#"{"core":"./core.mjs","entry":"constructor","bindings":{}}"#,
            r#"{"core":"./core.mjs","entry":"mount","bindings":{"x":{"args":1,"op":{"read":{"arg":1}}}}}"#,
            r#"{"core":"./core.mjs","entry":"mount","bindings":{"x":{"args":0,"op":{"read":{"slot":64}}}}}"#,
            r#"{"core":"./core.mjs","entry":"mount","bindings":{"x":{"args":0,"op":{"read":{"literal":{"__proto__":{}}}}}}}"#,
        ] {
            assert!(
                generate(&serde_json::from_str(input).unwrap()).is_err(),
                "{input}"
            );
        }
    }
    #[test]
    fn emits_immediate_native_call_and_later_rust_callbacks() {
        let input = r#"{
          "core":"./core.mjs","entry":"mount","exports":["mount","opened","failed"],
          "bindings":{"open":{"args":1,"op":{"promise":{
            "value":{"call":{"on":{"global":"navigator"},"method":"getDisplayMedia","args":[]}},
            "ok":"opened","err":"failed","args":[{"arg":0}],"retain_result":true
          }}}}
        }"#;
        let output = generate(&serde_json::from_str(input).unwrap()).unwrap();
        let call = output
            .find("try { promise = (globalThis[\"navigator\"])[\"getDisplayMedia\"]();")
            .unwrap();
        let resolution = output
            .find("Promise.resolve(promise).then(result => core.opened(...values, keep(result))")
            .unwrap();
        assert!(call < resolution);
        assert!(output.contains("core.failed(...values, keep(error))"));
        assert!(output.ends_with("core.mount();\n"));
    }
    #[test]
    fn typed_manifest_generates_rust_without_changing_host_output() {
        let input = r#"{"core":"./core.mjs","entry":"mount","bindings":{
            "find":{"args":["&str","u32","bool","f64"],"result":"handle","op":{"read":{"arg":0}}}
        }}"#;
        let typed = serde_json::from_str(input).unwrap();
        let untyped =
            serde_json::from_str(&input.replace(r#"["&str","u32","bool","f64"]"#, "4")).unwrap();
        assert_eq!(generate(&typed).unwrap(), generate(&untyped).unwrap());
        assert!(
            rust_declarations(&typed)
                .unwrap()
                .contains("pub safe fn find(a0: &str, a1: u32, a2: bool, a3: f64) -> u32;")
        );
        assert!(
            rust_declarations(&untyped)
                .unwrap_err()
                .contains("list of argument types")
        );
        assert!(serde_json::from_str::<Manifest>(&input.replace("&str", "*mut u8")).is_err());
        let keyword = serde_json::from_str(&input.replace("find", "type")).unwrap();
        assert!(rust_declarations(&keyword).is_err());
    }

    #[test]
    fn canvas_pixels_declarations_and_guarded_calls_match_the_profile() {
        let profile = include_str!("../../../browser-rust/js-dom/profiles/canvas_pixels.json");
        let module = include_str!("../../../browser-rust/js-dom/src/canvas_pixels_imports.rs");
        let mut profile: Manifest = serde_json::from_str(profile).unwrap();
        assert_eq!(rust_declarations(&profile).unwrap(), module);
        let output = generate(&profile).unwrap();
        assert!(output.contains(r#"["set"]([a2, a3, a4, a5], a1); return true;"#));
        profile.bindings.get_mut("pixel_write").unwrap().args = Arguments::Arity(5);
        assert!(generate(&profile).unwrap_err().contains("argument 5"));
    }

    #[test]
    fn only_guarded_synchronous_copy_can_borrow_bytes() {
        let input = include_str!("../../../browser-rust/js-dom/profiles/canvas_pixels.json");
        let mut profile: Manifest = serde_json::from_str(input).unwrap();
        let copy = profile.bindings.get_mut("pixel_copy").unwrap();
        assert!(copy.check_byte_args().is_ok());
        copy.guarded = false;
        assert!(copy.check_byte_args().is_err());
        copy.guarded = true;
        copy.result = ResultType::Handle;
        assert!(copy.check_byte_args().is_err());
        copy.result = ResultType::Bool;
        copy.args = Arguments::Arity(2);
        assert!(copy.check_byte_args().is_err());
        copy.args = Arguments::Typed(vec![RustArgument::U32, RustArgument::Bytes]);
        copy.op = Op::Read(Expr::Arg(1));
        assert!(generate(&profile).is_err());
        assert!(rust_declarations(&profile).is_err());
    }

    #[test]
    fn try_call_requires_a_guard_a_method_and_a_boolean_result() {
        let input = include_str!("../../../browser-rust/js-dom/profiles/canvas_pixels.json");
        let mut profile: Manifest = serde_json::from_str(input).unwrap();
        let put = profile.bindings.get_mut("pixel_put").unwrap();
        put.guarded = false;
        assert!(generate(&profile).is_err());
        let put = profile.bindings.get_mut("pixel_put").unwrap();
        put.guarded = true;
        put.result = ResultType::Word;
        assert!(generate(&profile).is_err());
        let put = profile.bindings.get_mut("pixel_put").unwrap();
        put.result = ResultType::Bool;
        put.op = Op::TryCall(Expr::Handle(0));
        assert!(generate(&profile).is_err());
    }

    #[test]
    fn download_profile_checks_rust_declarations_and_callback_arity() {
        let profile = include_str!("../../../browser-rust/js-dom/profiles/canvas_download.json");
        let module = include_str!("../../../browser-rust/js-dom/src/canvas_download_imports.rs");
        let profile: Manifest = serde_json::from_str(profile).unwrap();
        assert_eq!(rust_declarations(&profile).unwrap(), module);
        assert!(generate(&profile).unwrap().contains(DOWNLOAD_PNG));
        let mut exports = BTreeMap::from([("mount".into(), 0), ("save".into(), 1)]);
        assert!(check_callback_arities(&profile, &exports).is_err());
        exports.insert("dispatched".into(), 1);
        assert!(check_callback_arities(&profile, &exports).is_err());
        exports.insert("dispatched".into(), 2);
        check_callback_arities(&profile, &exports).unwrap();
    }

    #[test]
    fn download_only_accepts_typed_id_filename_and_token() {
        let input = include_str!("../../../browser-rust/js-dom/profiles/canvas_download.json");
        let mut profile: Manifest = serde_json::from_str(input).unwrap();
        let download = profile.bindings.get_mut("download_png").unwrap();
        download.guarded = true;
        assert!(generate(&profile).is_err());
        let download = profile.bindings.get_mut("download_png").unwrap();
        download.guarded = false;
        download.args = Arguments::Arity(3);
        assert!(generate(&profile).is_err());
        use RustArgument::{Str, U32};
        profile.bindings.get_mut("download_png").unwrap().args =
            Arguments::Typed(vec![Str, U32, Str]);
        assert!(generate(&profile).is_err());
        profile.bindings.remove("download_png");
        assert!(!generate(&profile).unwrap().contains(DOWNLOAD_PNG));
    }

    #[test]
    fn tab_audio_web_crate_exports_match_its_profile() {
        let profile = include_str!("../../../browser-rust/js-dom/profiles/tab_audio.json");
        let module = include_str!("../../../browser-rust/js-dom/src/tab_audio_imports.rs");
        let profile = serde_json::from_str(profile).unwrap();
        assert_eq!(rust_declarations(&profile).unwrap(), module);
        generate(&profile).unwrap();
    }

    #[test]
    fn actual_export_arities_cover_entry_events_frames_and_promise_paths() {
        let mut m: Manifest = serde_json::from_str(r#"{
          "core":"./core.mjs","entry":"mount",
          "bindings":{
            "listen":{"args":1,"result":"handle","op":{"listen":{"on":{"handle":0},"event":"ended","callback":"ended","args":[{"arg":0}],"once":true}}},
            "frame":{"args":0,"op":{"frame":{"callback":"frame","args":[]}}},
            "open":{"args":1,"op":{"promise":{"value":{"literal":null},"ok":"opened","err":"failed","args":[{"arg":0}],"retain_result":true}}}
          }
        }"#).unwrap();
        let arities = [
            ("mount", 0),
            ("ended", 1),
            ("frame", 0),
            ("opened", 2),
            ("failed", 2),
        ]
        .into_iter()
        .map(|(name, n)| (name.to_owned(), n))
        .collect::<BTreeMap<_, _>>();
        check_callback_arities(&m, &arities).unwrap();
        for name in arities.keys() {
            let mut wrong = arities.clone();
            *wrong.get_mut(name).unwrap() += 1;
            assert!(
                check_callback_arities(&m, &wrong)
                    .unwrap_err()
                    .contains(name)
            );
        }
        let Op::Promise { args, .. } = &mut m.bindings.get_mut("open").unwrap().op else {
            unreachable!()
        };
        args.clear();
        assert_eq!(
            check_callback_arities(&m, &arities).unwrap_err(),
            "browser callback \"opened\" forwards 1 argument(s) but its Rust export takes 2"
        );
    }
}
