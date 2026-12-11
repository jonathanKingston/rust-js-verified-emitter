//! Named Rust functions passed to the checked host as callbacks.
//!
//! A callback is a plain `fn` item that Rust reifies to a function pointer,
//! such as `on_click` in `dom_event_function(on_click)`. It captures nothing.
//! The host calls it with the application state that the `callback_state`
//! export returned, so its first parameter is `&mut State`. The emitted
//! function checks every argument it receives, as an export does.
use super::*;

/// The contract text for the `&mut` state parameter of a callback.
const STATE_CONTRACT: &str = "&mut state";

/// Collect the functions that some body reifies to a function pointer.
pub(super) fn targets(functions: &BTreeMap<Id, Declaration>) -> BTreeSet<Id> {
    fn walk(value: &Value, found: &mut BTreeSet<Id>) {
        match value {
            Value::Object(map) => {
                if let Some(Value::Object(reference)) = map.get("FnDef")
                    && let Some(id) = reference
                        .get("kind")
                        .and_then(|kind| kind.get("Fun"))
                        .and_then(Value::as_u64)
                    && let Ok(id) = Id::try_from(id)
                {
                    found.insert(id);
                }
                map.values().for_each(|item| walk(item, found));
            }
            Value::Array(items) => items.iter().for_each(|item| walk(item, found)),
            _ => {}
        }
    }
    let mut found = BTreeSet::new();
    for decl in functions.values() {
        walk(&decl.body, &mut found);
    }
    found
}

impl Module {
    /// Check that a reified function can be called back by the host.
    pub(super) fn check_callback_target(&self, decl: &Declaration) -> Result<()> {
        if decl.item_meta.name.iter().any(PathPart::closure) {
            return Err(
                "closures are outside the subset; pass a named fn as a host callback".into(),
            );
        }
        if self.bindings.callback_state.is_none() {
            return Err("function pointers need a checked callback state".into());
        }
        if !decl.item_meta.is_local || decl.item_meta.is_extern || decl.src != "Normal" {
            return Err("only local named functions can be host callbacks".into());
        }
        if ["types", "const_generics", "trait_clauses"]
            .iter()
            .any(|key| decl.generics.get(*key).is_some_and(|args| !args.is_empty()))
        {
            return Err("host callbacks cannot be generic".into());
        }
        Ok(())
    }

    /// The record type of the state that every callback receives.
    fn callback_state(&self) -> Result<Id> {
        let name = self
            .bindings
            .callback_state
            .as_deref()
            .ok_or("function pointers need a checked callback state")?;
        let mut matches = self.functions.values().filter(|decl| {
            decl.item_meta.is_local
                && !decl.item_meta.is_extern
                && decl.item_meta.attr_info.public
                && decl.src == "Normal"
                && short_name(&decl.item_meta).ok() == Some(name)
        });
        let (Some(decl), None) = (matches.next(), matches.next()) else {
            return Err(format!(
                "callback state export {name:?} must resolve uniquely"
            ));
        };
        let signature: Signature = decode(&decl.signature)?;
        match signature.output.get() {
            Type::Adt(adt) if adt.builtin.is_none() => Ok(adt.id),
            _ => Err(format!(
                "callback state export {name:?} must return a record"
            )),
        }
    }

    /// The host contract of a callback function pointer, such as
    /// `fn(&mut state,{raw:u32})`.
    pub(super) fn callback_contract(&self, signature: &FnPtrSignature) -> Result<String> {
        if signature.is_unsafe || signature.is_variadic || signature.abi != "Rust" {
            return Err("host callbacks must be safe Rust-ABI function pointers".into());
        }
        if !signature.output.get().unit() {
            return Err("host callbacks must return ()".into());
        }
        let state = self.callback_state()?;
        let [first, rest @ ..] = signature.inputs.as_slice() else {
            return Err("host callbacks take the state as their first argument".into());
        };
        let Type::Ref(_, base, Mutability::Mut) = first.get() else {
            return Err("host callbacks take the state as `&mut`".into());
        };
        if !matches!(base.get(), Type::Adt(adt) if adt.id == state && adt.builtin.is_none()) {
            return Err("host callback state disagrees with the callback state export".into());
        }
        let mut params = vec![STATE_CONTRACT.to_owned()];
        for input in rest {
            if matches!(input.get(), Type::Ref(..) | Type::FnPtr(_)) {
                return Err("host callback arguments must be owned values".into());
            }
            params.push(self.owned_public_arg(input.get())?.contract()?);
        }
        Ok(format!("fn({})", params.join(",")))
    }
}

impl FunctionEmitter<'_> {
    /// Lower `f as fn(..)` for a named callback to the emitted function.
    pub(super) fn function_pointer(&self, constant: &Constant) -> Result<String> {
        let ConstantKind::FnDef(reference) = &constant.kind else {
            return Err("only named functions can become function pointers".into());
        };
        let FunctionKind::Fun(id) = reference.kind;
        if ["types", "const_generics", "trait_refs"].iter().any(|key| {
            reference
                .generics
                .get(*key)
                .is_some_and(|args| !args.is_empty())
        }) {
            return Err("host callbacks cannot be generic".into());
        }
        let decl = lookup(&self.module.functions, id, "callback")?;
        self.module.check_callback_target(decl)?;
        self.module.function_name(decl)
    }
}
