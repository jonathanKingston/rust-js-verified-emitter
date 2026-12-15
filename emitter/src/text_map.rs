//! Equality-only operations on standard BTreeMap<String, String | u32>.
//! No operation observes the ordering of the underlying JS Map. Public borrows
//! are opaque module-local tokens, never user-supplied JS collections.
use super::*;

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum MapValue {
    Text,
    U32,
}

impl MapValue {
    pub(super) fn tag(self) -> &'static str {
        match self {
            Self::Text => "text",
            Self::U32 => "u32",
        }
    }

    fn accepts(self, module: &Module, ty: &Type) -> bool {
        match self {
            Self::Text => module.is_string(ty),
            Self::U32 => ty.unsigned("U32"),
        }
    }
}

pub(super) const SOURCE: &str = r#"const $maps = { text: new WeakMap(), u32: new WeakMap() };
function $newMap(store) {
  const token = {};
  store.set(token, new Map());
  return token;
}
function $mapOption(value) {
  return value === undefined ? null : { value };
}
function $mapInsert(map, key, value) {
  const old = map.get(key);
  map.set(key, value);
  return $mapOption(old);
}
function $mapRemove(map, key) {
  const old = map.get(key);
  map.delete(key);
  return $mapOption(old);
}"#;

fn map_path(path: &[PathPart]) -> bool {
    matches!(path, [root, collections, btree, map]
        if root.ident() == Some("alloc") && collections.ident() == Some("collections")
        && btree.ident() == Some("btree") && map.ident() == Some("map"))
}

impl Module {
    pub(super) fn text_map(&self, adt: &Adt) -> Option<MapValue> {
        let meta = &self.records.get(&adt.id)?.item_meta;
        let (name, path) = meta.name.split_last()?;
        if meta.is_local
            || name.ident() != Some("BTreeMap")
            || !map_path(path)
            || adt.builtin.is_some()
            || adt
                .generics
                .iter()
                .any(|(key, args)| key != "types" && !args.is_empty())
        {
            return None;
        }
        let [key, value, allocator] = adt.generics.get("types")?.as_slice() else {
            return None;
        };
        let key = decode::<Untagged<Type>>(key).ok()?;
        let allocator = decode::<Untagged<Type>>(allocator).ok()?;
        if !self.is_string(key.get())
            || !matches!(allocator.get(), Type::Adt(a)
            if self.std_type(a, "alloc", "alloc", "Global") && a.generics.values().all(Vec::is_empty))
        {
            return None;
        }
        let value = decode::<Untagged<Type>>(value).ok()?;
        [MapValue::Text, MapValue::U32]
            .into_iter()
            .find(|kind| kind.accepts(self, value.get()))
    }
}

impl FunctionEmitter<'_> {
    pub(super) fn map_call(
        &mut self,
        meta: &ItemMeta,
        name: &str,
        operands: &[Operand],
        args: &[String],
        dest: &Type,
    ) -> Option<String> {
        let [path @ .., PathPart::Other(implementation), _] = meta.name.as_slice() else {
            return None;
        };
        if meta.is_local || !map_path(path) {
            return None;
        }
        let (adt, access) = match operands {
            [] if name == "new" => {
                let Type::Adt(adt) = dest else { return None };
                (adt, None)
            }
            [first, ..] => {
                let Type::Ref(_, base, access) = first.ty() else {
                    return None;
                };
                let Type::Adt(adt) = base.get() else {
                    return None;
                };
                (adt, Some(access))
            }
            _ => return None,
        };
        let module = self.module;
        let kind = module.text_map(adt)?;
        if implementation
            .pointer("/Impl/Ty/skip_binder/Untagged/Adt/id")?
            .as_u64()?
            != adt.id as u64
        {
            return None;
        }
        let store = format!("$maps.{}", kind.tag());
        let borrowed_key = |ty: &Type| {
            matches!(ty, Type::Ref(_, base, Mutability::Shared)
            if base.get().builtin("Str") || module.is_string(base.get()))
        };
        let option = |borrowed| {
            let Type::Adt(adt) = dest else { return false };
            module.is_option(adt) && module.option_item(adt).is_some_and(|item| {
                if borrowed {
                    matches!(item.get(), Type::Ref(_, base, Mutability::Shared) if kind.accepts(module, base.get()))
                } else {
                    kind.accepts(module, item.get())
                }
            })
        };
        let code = match (name, access, operands) {
            ("new", None, []) => format!("$newMap({store})"),
            ("len", Some(Mutability::Shared), [_]) if dest.unsigned("Usize") => {
                format!("{store}.get({}).size", args[0])
            }
            ("is_empty", Some(Mutability::Shared), [_]) if dest.boolean() => {
                format!("({store}.get({}).size === 0)", args[0])
            }
            ("contains_key", Some(Mutability::Shared), [_, key])
                if borrowed_key(key.ty()) && dest.boolean() =>
            {
                format!("{store}.get({}).has({})", args[0], args[1])
            }
            ("get", Some(Mutability::Shared), [_, key])
                if borrowed_key(key.ty()) && option(true) =>
            {
                format!("$mapOption({store}.get({}).get({}))", args[0], args[1])
            }
            ("insert", Some(Mutability::Mut), [_, key, value])
                if module.is_string(key.ty())
                    && kind.accepts(module, value.ty())
                    && option(false) =>
            {
                format!(
                    "$mapInsert({store}.get({}), {}, {})",
                    args[0], args[1], args[2]
                )
            }
            ("remove", Some(Mutability::Mut), [_, key])
                if borrowed_key(key.ty()) && option(false) =>
            {
                format!("$mapRemove({store}.get({}), {})", args[0], args[1])
            }
            _ => return None,
        };
        self.emission.helpers.insert(Helper::TextMap);
        Some(code)
    }
}
