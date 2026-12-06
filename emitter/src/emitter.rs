//! JavaScript lowering for a small LLBC subset. Unknown shapes fail at emission.

use crate::llbc::{self, *};
use crate::scalar_bindings::{CHECKED_U32_ADD, SCALAR_IMPORT, STRICT_EQ, STRICT_NE};
use serde::de::DeserializeOwned;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;

const BANNER: &str = "// Generated from Charon LLBC.\n";

fn js_string(value: &str) -> String {
    serde_json::to_string(value).expect("serializing a string is infallible")
}

fn decode<T: DeserializeOwned>(value: &Value) -> Result<T> {
    serde_json::from_value(value.clone()).map_err(|err| format!("unsupported LLBC shape: {err}"))
}

fn identifier(name: &str) -> Result<&str> {
    let mut chars = name.chars();
    if chars
        .next()
        .is_some_and(|c| c == '_' || c.is_ascii_alphabetic())
        && chars.all(|c| c == '_' || c.is_ascii_alphanumeric())
    {
        Ok(name)
    } else {
        Err(format!("unsupported identifier: {name:?}"))
    }
}

fn lookup<'a, T>(table: &'a BTreeMap<Id, T>, id: Id, label: &str) -> Result<&'a T> {
    table
        .get(&id)
        .ok_or_else(|| format!("unknown {label} {id}"))
}

fn short_name(meta: &ItemMeta) -> Result<&str> {
    identifier(
        meta.name
            .last()
            .and_then(PathPart::ident)
            .ok_or_else(|| "missing declaration name".to_owned())?,
    )
}

impl Type {
    fn unsigned(&self, width: &str) -> bool {
        matches!(self, Self::Scalar(Scalar::Integer(IntegerType::Unsigned(name))) if name == width)
    }

    fn boolean(&self) -> bool {
        matches!(self, Self::Scalar(Scalar::Bool))
    }

    fn builtin(&self, name: &str) -> bool {
        matches!(self, Self::Adt(adt) if adt.builtin.as_deref() == Some(name))
    }

    fn unit(&self) -> bool {
        matches!(self, Self::Adt(adt) if adt.builtin.as_deref() == Some("Tuple")
            && adt.generics.values().all(Vec::is_empty))
    }

    fn host_type(&self) -> bool {
        self.unsigned("U32")
            || self.boolean()
            || self.unit()
            || matches!(self, Self::Ref(_, target, Mutability::Shared) if target.get().builtin("Str"))
    }

    fn public_type(&self) -> Option<&'static str> {
        if self.unsigned("U32") {
            Some("number")
        } else if self.boolean() {
            Some("boolean")
        } else if self.unit() {
            Some("void")
        } else {
            None
        }
    }
}

fn constant(value: &Constant) -> Result<String> {
    match &value.kind {
        ConstantKind::Integer(IntegerConstant::Unsigned(width, value))
            if width == "U32" || width == "Usize" =>
        {
            value
                .parse::<u32>()
                .map(|value| value.to_string())
                .map_err(|_| format!("integer outside supported range: {value}"))
        }
        ConstantKind::Bool(value) => Ok(value.to_string()),
        ConstantKind::Str(value) => Ok(js_string(value)),
        _ => Err("unsupported constant".into()),
    }
}

#[derive(Clone, Copy, Ord, PartialOrd, Eq, PartialEq)]
enum Helper {
    Scalar,
    Bool,
    Index,
    U32,
}

impl Helper {
    fn source(self) -> &'static str {
        match self {
            Self::Scalar => SCALAR_IMPORT,
            Self::Bool => {
                r#"function $bool(value) {
  if (typeof value !== "boolean") throw new TypeError("Expected a Rust bool");
}"#
            }
            Self::Index => {
                r#"function $index(array, index) {
  if (index >= array.length) throw new Error("Rust panic");
  return array[index];
}"#
            }
            Self::U32 => {
                r#"function $u32(value) {
  if (!Number.isInteger(value) || value < 0 || value > 0xffffffff) {
    throw new RangeError("Expected a Rust u32");
  }
}"#
            }
        }
    }
}

struct Module {
    functions: BTreeMap<Id, Declaration>,
    records: BTreeMap<Id, TypeDeclaration>,
    globals: BTreeMap<Id, GlobalDeclaration>,
    bindings: Bindings,
}

#[derive(Default)]
struct Emission {
    helpers: BTreeSet<Helper>,
    imports: Vec<(Id, String)>,
}

pub fn emit(source: Source, bindings: Bindings) -> Result<(String, String)> {
    if source.charon_version != "0.1.336" || source.translated.preset != "Aeneas" {
        return Err("expected Charon 0.1.336 with the Aeneas LLBC preset".into());
    }
    let crate_ = source.translated;
    Module {
        functions: crate_
            .fun_decls
            .into_iter()
            .flatten()
            .map(|d| (d.def_id, d))
            .collect(),
        records: crate_
            .type_decls
            .into_iter()
            .flatten()
            .map(|d| (d.def_id, d))
            .collect(),
        globals: crate_
            .global_decls
            .into_iter()
            .flatten()
            .map(|d| (d.def_id, d))
            .collect(),
        bindings,
    }
    .emit()
}

impl Module {
    fn fields(&self, adt: &Adt) -> Result<Vec<String>> {
        if adt.builtin.is_some() || adt.generics.values().any(|args| !args.is_empty()) {
            return Err("only non-generic named records are supported".into());
        }
        let decl = lookup(&self.records, adt.id, "record")?;
        if !decl.item_meta.is_local {
            return Err("only local structs are supported".into());
        }
        let RecordKind::Struct(fields) = decode(&decl.kind)?;
        fields
            .into_iter()
            .map(|field| {
                let ty = field.ty.get();
                if !(ty.unsigned("U32") || ty.boolean()) {
                    return Err("record fields must be u32 or bool".into());
                }
                Ok(identifier(&field.name)?.to_owned())
            })
            .collect()
    }

    fn emit(&self) -> Result<(String, String)> {
        let mut emission = Emission::default();
        let mut outputs = Vec::new();
        let mut declarations = Vec::new();
        let mut exports = Vec::new();
        let mut export_names = BTreeSet::new();
        for decl in self
            .functions
            .values()
            .filter(|d| d.item_meta.is_local && !d.item_meta.is_extern)
        {
            let name = short_name(&decl.item_meta)?;
            let export = if decl.item_meta.attr_info.public && decl.src == "Normal" {
                let export =
                    identifier(self.bindings.exports.get(name).map_or(name, String::as_str))?;
                if !export_names.insert(export) {
                    return Err(format!("duplicate JS export {export:?}"));
                }
                exports.push(format!("$f{} as {export}", decl.def_id));
                Some(export)
            } else {
                None
            };
            let (code, typing) = FunctionEmitter::new(self, &mut emission, decl)
                .and_then(|mut emitter| emitter.emit(export))
                .map_err(|err| format!("{name}: {err}"))?;
            outputs.push(code);
            if let Some(typing) = typing {
                declarations.push(typing);
            }
        }
        if exports.is_empty() {
            return Err("module has no supported public functions".into());
        }
        let code = emission
            .imports
            .into_iter()
            .map(|(_, value)| value)
            .chain(
                emission
                    .helpers
                    .into_iter()
                    .map(|helper| helper.source().into()),
            )
            .chain(outputs)
            .chain([format!("export {{ {} }};", exports.join(", "))])
            .collect::<Vec<_>>()
            .join("\n\n");
        Ok((
            format!("{BANNER}{code}\n"),
            format!("{BANNER}{}\n", declarations.join("\n")),
        ))
    }

    fn place(&self, place: &Place, writing: bool) -> Result<String> {
        match &place.kind {
            PlaceKind::Local(id) => Ok(format!("v{id}")),
            PlaceKind::Global(global) if !writing => {
                let global = lookup(&self.globals, global.id, "global")?;
                let ty: Untagged<Type> = decode(&global.ty)?;
                if global.global_kind == "AnonConst" && ty.get().builtin("Str") {
                    let value: Untagged<Constant> = decode(&global.value)?;
                    constant(value.get())
                } else {
                    Err("only literal string globals are supported".into())
                }
            }
            PlaceKind::Projection(base, Projection::Deref)
                if !writing && matches!(base.ty.get(), Type::Ref(..)) =>
            {
                self.place(base, false)
            }
            PlaceKind::Projection(base, Projection::Field(None, index)) => {
                let Type::Adt(adt) = base.ty.get() else {
                    return Err("fields require a named record".into());
                };
                let fields = self.fields(adt)?;
                let field = fields
                    .get(*index)
                    .ok_or_else(|| format!("unknown field {index}"))?;
                Ok(format!("{}.{field}", self.place(base, false)?))
            }
            _ => Err(format!(
                "unsupported {} place",
                if writing { "write" } else { "read" }
            )),
        }
    }

    fn operand(&self, operand: &Operand) -> Result<String> {
        match operand {
            Operand::Const(value) => constant(value.get()),
            Operand::Move(place) => self.place(place, false),
            Operand::Copy(place, _) => {
                let ty = place.ty.get();
                if !(ty.unsigned("U32") || ty.unsigned("Usize") || ty.boolean()) {
                    return Err("copies of non-scalar places are outside the subset".into());
                }
                self.place(place, false)
            }
        }
    }

    fn operands(&self, operands: &[Operand]) -> Result<Vec<String>> {
        operands
            .iter()
            .map(|operand| self.operand(operand))
            .collect()
    }
}

impl Operand {
    fn ty(&self) -> &Type {
        match self {
            Self::Const(value) => value.get().ty.get(),
            Self::Copy(place, _) | Self::Move(place) => place.ty.get(),
        }
    }
}

struct FunctionEmitter<'a> {
    module: &'a Module,
    emission: &'a mut Emission,
    decl: &'a Declaration,
}

impl<'a> FunctionEmitter<'a> {
    fn new(module: &'a Module, emission: &'a mut Emission, decl: &'a Declaration) -> Result<Self> {
        if ["types", "const_generics", "trait_clauses"]
            .iter()
            .any(|key| decl.generics.get(*key).is_some_and(|args| !args.is_empty()))
        {
            return Err("generic functions are outside the subset".into());
        }
        Ok(Self {
            module,
            emission,
            decl,
        })
    }

    fn value(&mut self, value: &Rvalue, target: &Type) -> Result<String> {
        let module = self.module;
        match value {
            Rvalue::Use(value, _) => module.operand(value),
            Rvalue::BinaryOp(op @ (BinaryOp::Eq | BinaryOp::Ne), left, right) => {
                let both_u32 = left.ty().unsigned("U32") && right.ty().unsigned("U32");
                let both_bool = left.ty().boolean() && right.ty().boolean();
                if !target.boolean() || !(both_u32 || both_bool) {
                    return Err("equality requires two u32s or two bools and a bool result".into());
                }
                let operator = if matches!(op, BinaryOp::Eq) {
                    STRICT_EQ
                } else {
                    STRICT_NE
                };
                let left = module.operand(left)?;
                let right = module.operand(right)?;
                Ok(format!("{left} {operator} {right}"))
            }
            Rvalue::BinaryOp(op, left, right) => {
                if !left.ty().unsigned("U32") || !right.ty().unsigned("U32") {
                    return Err("unsupported rvalue: BinaryOp with non-u32 operands".into());
                }
                let left = module.operand(left)?;
                let right = module.operand(right)?;
                let lowered = match op {
                    BinaryOp::Lt => "$lt",
                    BinaryOp::Gt => "$gt",
                    BinaryOp::Add(Overflow::Panic) if target.unsigned("U32") => CHECKED_U32_ADD,
                    BinaryOp::Sub(Overflow::Panic) if target.unsigned("U32") => "$sub",
                    _ => return Err("unsupported rvalue: BinaryOp".into()),
                };
                self.emission.helpers.insert(Helper::Scalar);
                Ok(format!("{lowered}({left}, {right})"))
            }
            Rvalue::UnaryOp(UnaryOp::Cast(ty), operand)
                if ty.unsigned("Usize") && operand.ty().unsigned("U32") =>
            {
                module.operand(operand)
            }
            Rvalue::Ref(borrow) => {
                if let Type::Ref(_, base, mutability) = target {
                    let ty = base.get();
                    if matches!(borrow.kind, BorrowKind::Shared)
                        && *mutability == Mutability::Shared
                        && (ty.builtin("Str") || matches!(ty, Type::Array(..)))
                    {
                        return module.place(&borrow.place, false);
                    }
                    if matches!(borrow.kind, BorrowKind::Mut | BorrowKind::TwoPhaseMut)
                        && *mutability == Mutability::Mut
                        && let Type::Adt(adt) = ty
                        && matches!(borrow.place.kind, PlaceKind::Local(_))
                    {
                        module.fields(adt)?;
                        return module.place(&borrow.place, false);
                    }
                }
                Err("unsupported rvalue: Ref".into())
            }
            Rvalue::Aggregate(shape, operands) => {
                let values = module.operands(operands)?;
                match shape {
                    Aggregate::Array(ty, _, _) if ty.get().unsigned("U32") => {
                        Ok(format!("[{}]", values.join(", ")))
                    }
                    Aggregate::Adt(adt, None, None) => {
                        if adt.builtin.as_deref() == Some("Tuple")
                            && values.is_empty()
                            && target.unit()
                        {
                            return Ok("undefined".into());
                        }
                        let fields = module.fields(adt)?;
                        if fields.len() != values.len() {
                            return Err("record field count mismatch".into());
                        }
                        let items = fields
                            .iter()
                            .zip(values)
                            .map(|(field, value)| format!("{field}: {value}"))
                            .collect::<Vec<_>>();
                        Ok(format!("{{ {} }}", items.join(", ")))
                    }
                    _ => Err("unsupported rvalue: Aggregate".into()),
                }
            }
            _ => Err("unsupported rvalue: UnaryOp".into()),
        }
    }

    fn call(&mut self, call: &Call, destination: &Type) -> Result<String> {
        let llbc::Function::Regular(reference) = &call.func;
        let FunctionKind::Fun(id) = reference.kind;
        let decl = lookup(&self.module.functions, id, "callee")?;
        let meta = &decl.item_meta;
        let name = short_name(meta)?;
        let args = self.module.operands(&call.args)?;
        let joined = args.join(", ");
        if meta.is_local && meta.is_extern {
            let signature: Signature = decode(&decl.signature)?;
            if signature.is_variadic
                || !signature.output.get().host_type()
                || !signature.inputs.iter().all(|ty| ty.get().host_type())
            {
                return Err(format!("unsupported host signature for {name:?}"));
            }
            let Body::Extern(external) = decode(&decl.body)? else {
                return Err("expected an unlinked foreign function".into());
            };
            let (module, imported) = self
                .module
                .bindings
                .imports
                .get(&external.symbol)
                .filter(|_| external.definition == "Unlinked")
                .ok_or_else(|| format!("missing host import for {:?}", external.symbol))?;
            let alias = format!("$host{}", decl.def_id);
            if !self
                .emission
                .imports
                .iter()
                .any(|(id, _)| *id == decl.def_id)
            {
                self.emission.imports.push((
                    decl.def_id,
                    format!(
                        "import {{ {} as {alias} }} from {};",
                        identifier(imported)?,
                        js_string(module)
                    ),
                ));
            }
            return Ok(format!("{alias}({joined})"));
        }
        if meta.is_local {
            if ["types", "const_generics", "trait_refs"].iter().any(|key| {
                reference
                    .generics
                    .get(*key)
                    .is_some_and(|args| !args.is_empty())
            }) {
                return Err("generic call".into());
            }
            return Ok(format!("$f{}({joined})", decl.def_id));
        }
        if let [root, owner, PathPart::Other(_), _] = meta.name.as_slice()
            && root.ident() == Some("core")
        {
            match (owner.ident(), name, call.args.as_slice()) {
                (Some("fmt"), "from_str", [_]) => {
                    // Literal formatting arguments only feed the supported panic_fmt path.
                    return Ok(args[0].clone());
                }
                (Some("array"), "index", [receiver, index]) => {
                    if let Type::Ref(_, array, Mutability::Shared) = receiver.ty()
                        && let Type::Array(element, _, _) = array.get()
                        && element.get().unsigned("U32")
                        && index.ty().unsigned("Usize")
                        && matches!(destination, Type::Ref(_, value, Mutability::Shared)
                            if value.get().unsigned("U32"))
                    {
                        self.emission.helpers.insert(Helper::Index);
                        return Ok(format!("$index({joined})"));
                    }
                }
                _ => {}
            }
        }
        Err(format!("foreign Rust call {name:?}"))
    }

    fn switch(&mut self, switch: &Switch, depth: usize, lines: &mut Vec<String>) -> Result<()> {
        let Scrutinee::Value(condition) = &switch.data.scrutinee;
        let indent = "  ".repeat(depth);
        if condition.ty().boolean() {
            let [(label, branch)] = switch.data.branches.as_slice() else {
                return Err("expected one Boolean false label".into());
            };
            let when_false = switch
                .branches
                .get(*branch)
                .ok_or("missing Boolean false branch")?;
            let when_true = switch
                .branches
                .get(switch.data.fallback)
                .ok_or("missing Boolean true branch")?;
            if switch.branches.len() != 2
                || *branch == switch.data.fallback
                || !label.get().ty.get().boolean()
                || !matches!(label.get().kind, ConstantKind::Bool(false))
            {
                return Err("expected a Boolean false branch and a true fallback".into());
            }
            lines.push(format!(
                "{indent}if ({}) {{",
                self.module.operand(condition)?
            ));
            self.block(when_true, depth + 1, lines)?;
            lines.push(format!("{indent}}} else {{"));
            self.block(when_false, depth + 1, lines)?;
            lines.push(format!("{indent}}}"));
            return Ok(());
        }
        if !condition.ty().unsigned("U32") {
            return Err("only bool and u32 switches are supported".into());
        }

        let mut labels = vec![Vec::new(); switch.branches.len()];
        let mut seen = BTreeSet::new();
        for (label, branch) in &switch.data.branches {
            let label = label.get();
            if !label.ty.get().unsigned("U32")
                || !matches!(&label.kind, ConstantKind::Integer(IntegerConstant::Unsigned(width, _)) if width == "U32")
            {
                return Err("u32 switch requires u32 labels".into());
            }
            let label = constant(label)?;
            if !seen.insert(label.clone()) {
                return Err("duplicate u32 switch label".into());
            }
            labels
                .get_mut(*branch)
                .ok_or("missing u32 switch branch")?
                .push(format!("case {label}:"));
        }
        labels
            .get_mut(switch.data.fallback)
            .ok_or("missing u32 switch default")?
            .push("default:".into());
        if labels.iter().any(Vec::is_empty) {
            return Err("unreferenced u32 switch branch".into());
        }

        lines.push(format!(
            "{indent}switch ({}) {{",
            self.module.operand(condition)?
        ));
        for (labels, arm) in labels.iter().zip(&switch.branches) {
            for label in labels {
                lines.push(format!("{indent}  {label}"));
            }
            lines.push(format!("{indent}  {{"));
            self.block(arm, depth + 2, lines)?;
            lines.push(format!("{indent}    break;"));
            lines.push(format!("{indent}  }}"));
        }
        lines.push(format!("{indent}}}"));
        Ok(())
    }

    fn block(&mut self, block: &Block, depth: usize, lines: &mut Vec<String>) -> Result<()> {
        let indent = "  ".repeat(depth);
        for statement in &block.statements {
            match &statement.kind {
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Borrowck(Borrowck::FakeRead(_)) => {}
                StatementKind::Assign(dest, value) => {
                    lines.push(format!(
                        "{indent}{} = {};",
                        self.module.place(dest, true)?,
                        self.value(value, dest.ty.get())?
                    ));
                }
                StatementKind::Call(statement) => {
                    if statement.on_unwind.statements.iter().any(|item| {
                        !matches!(
                            item.kind,
                            StatementKind::StorageDead(_)
                                | StatementKind::UnwindResume
                                | StatementKind::UndefinedBehavior
                        )
                    }) {
                        return Err("unwind with cleanup is outside the subset".into());
                    }
                    let dest = &statement.dest;
                    let call = self.call(&statement.call, dest.ty.get())?;
                    lines.push(format!(
                        "{indent}{} = {call};",
                        self.module.place(dest, true)?
                    ));
                }
                StatementKind::Switch(switch) => self.switch(switch, depth, lines)?,
                StatementKind::Return => lines.push(format!("{indent}return v0;")),
                StatementKind::Panic(panic) => {
                    let llbc::Function::Regular(reference) = &panic.call.func;
                    let FunctionKind::Fun(id) = reference.kind;
                    let target = lookup(&self.module.functions, id, "panic target")?;
                    if target.item_meta.lang_item.as_deref() != Some("PanicFmt") {
                        return Err("unsupported panic target".into());
                    }
                    lines.push(format!("{indent}throw new Error(\"Rust panic\");"));
                }
                StatementKind::UnwindResume | StatementKind::UndefinedBehavior => {
                    return Err("unsupported standalone unwind or undefined behaviour".into());
                }
            }
        }
        Ok(())
    }

    fn emit(&mut self, export: Option<&str>) -> Result<(String, Option<String>)> {
        let Body::Structured(body) = decode(&self.decl.body)? else {
            return Err("only functions with structured LLBC bodies are supported".into());
        };
        let Locals { arg_count, locals } = body.locals;
        let by_index: BTreeMap<_, _> = locals.iter().map(|local| (local.index, local)).collect();
        let args: Vec<_> = (1..=arg_count).map(|index| format!("v{index}")).collect();
        let local_names: Vec<_> = by_index
            .keys()
            .filter(|&&index| index == 0 || index > arg_count)
            .map(|index| format!("v{index}"))
            .collect();
        let mut lines = vec![format!(
            "function $f{}({}) {{",
            self.decl.def_id,
            args.join(", ")
        )];
        let typing = if let Some(export) = export {
            let mut params = Vec::new();
            for (index, arg) in args.iter().enumerate() {
                let local = lookup(&by_index, index + 1, "parameter")?;
                let (ty, validator, helper) = match local.ty.get().public_type() {
                    Some("number") => ("number", "$u32", Helper::U32),
                    Some("boolean") => ("boolean", "$bool", Helper::Bool),
                    _ => return Err("public inputs must be u32 or bool".into()),
                };
                self.emission.helpers.insert(helper);
                lines.push(format!("  {validator}({arg});"));
                params.push(format!(
                    "{}: {ty}",
                    identifier(local.name.as_deref().unwrap_or(arg))?
                ));
            }
            let ret = lookup(&by_index, 0, "return place")?
                .ty
                .get()
                .public_type()
                .ok_or_else(|| "public results must be u32, bool or unit".to_owned())?;
            Some(format!(
                "export function {export}({}): {ret};",
                params.join(", ")
            ))
        } else {
            None
        };
        lines.push(format!("  let {};", local_names.join(", ")));
        self.block(&body.body, 1, &mut lines)?;
        lines.push("}".into());
        Ok((lines.join("\n"), typing))
    }
}
