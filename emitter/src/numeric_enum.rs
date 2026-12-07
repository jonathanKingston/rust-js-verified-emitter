//! Lower fieldless repr(u32) enums to their unsigned discriminants.
use super::*;

impl Module {
    pub(super) fn u32_variants(&self, adt: &Adt) -> Result<BTreeMap<Id, u32>> {
        let decl = lookup(&self.records, adt.id, "enum")?;
        let unsupported = "only local fieldless #[repr(u32)] enums are supported";
        if !decl.item_meta.is_local
            || adt.builtin.is_some()
            || adt.generics.values().any(|args| !args.is_empty())
        {
            return Err(unsupported.into());
        }

        let layouts: Vec<TargetLayout> = decode(&decl.layout)?;
        if layouts.is_empty()
            || layouts.iter().any(|entry| {
                let repr = &entry.value.repr;
                repr.repr_algo != "Rust"
                    || repr.align_modif.is_some()
                    || repr.transparent
                    || !matches!(&repr.explicit_discr_type, Some(IntegerType::Unsigned(width)) if width == "U32")
            })
        {
            return Err(unsupported.into());
        }

        let variants: Vec<EnumVariant> = decode(decl.kind.get("Enum").ok_or(unsupported)?)?;
        let mut tags = BTreeSet::new();
        let mut result = BTreeMap::new();
        for variant in variants {
            let IntegerConstant::Unsigned(width, value) = &variant.discriminant;
            if !variant.fields.is_empty() || width != "U32" {
                return Err(unsupported.into());
            }
            let tag = value
                .parse::<u32>()
                .map_err(|_| "invalid enum discriminant")?;
            if !tags.insert(tag) || result.insert(variant.id, tag).is_some() {
                return Err("duplicate enum variant or discriminant".into());
            }
        }
        Ok(result)
    }
}

impl FunctionEmitter<'_> {
    pub(super) fn enum_switch(
        &mut self,
        switch: &Switch,
        place: &Place,
        adt: &Adt,
        depth: usize,
        lines: &mut Vec<String>,
    ) -> Result<()> {
        let mut variants = self.module.u32_variants(adt)?;
        if switch.data.fallback.is_some() {
            return Err("expected an exhaustive repr(u32) enum match".into());
        }
        let mut labels = vec![Vec::new(); switch.branches.len()];
        for (label, branch) in &switch.data.branches {
            let label = label.get();
            let ConstantKind::Discriminant(kind, variant) = &label.kind else {
                return Err("expected an enum variant label".into());
            };
            if kind.id != adt.id || !label.ty.get().unsigned("U32") {
                return Err("invalid enum variant label".into());
            }
            let tag = variants
                .remove(variant)
                .ok_or("unknown or repeated enum variant")?;
            labels
                .get_mut(*branch)
                .ok_or("missing enum arm")?
                .push(format!("case {tag}:"));
        }
        if !variants.is_empty() || labels.iter().any(Vec::is_empty) {
            return Err("expected an exhaustive repr(u32) enum match".into());
        }
        self.switch_arms(
            &self.place(place, false)?,
            &labels,
            &switch.branches,
            depth,
            lines,
        )
    }
}
