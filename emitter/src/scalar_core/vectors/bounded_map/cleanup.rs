use super::*;

// The witness retains every original drop and validates its source inventory.
// It does not authorize elision or assume a generated record destructor silent.
pub(super) struct Drops<'a, 'source> {
    source: &'a Source<'source>,
    output: l::Id,
    title: Option<(l::Id, l::Id)>,
    element: l::Id,
    ends: Vec<l::Id>,
    element_glue: l::Id,
    panic: l::Id,
}

impl<'a, 'source> Drops<'a, 'source> {
    pub(super) fn new(
        source: &'a Source<'source>,
        output: l::Id,
        title: l::Id,
        element: l::Id,
        scratch: l::Id,
    ) -> Result<Self> {
        Self::with_ends(
            source,
            output,
            Some((title, source.text.standard_destructor(source.crate_)?)),
            element,
            &[scratch, 1],
        )
    }

    pub(super) fn conditional(
        source: &'a Source<'source>,
        output: l::Id,
        element: l::Id,
        ends: &[l::Id],
    ) -> Result<Self> {
        Self::with_ends(source, output, None, element, ends)
    }

    fn with_ends(
        source: &'a Source<'source>,
        output: l::Id,
        title: Option<(l::Id, l::Id)>,
        element: l::Id,
        ends: &[l::Id],
    ) -> Result<Self> {
        let mut matching = source
            .crate_
            .translated
            .trait_impls
            .iter()
            .flatten()
            .filter(|entry| {
                entry["src"] == "Builtin"
                    && entry["impl_trait"]["generics"]["types"] == json!([source.locals[&element]])
            });
        let entry = matching.next().ok_or(CLEANUP)?;
        if matching.next().is_some() {
            return Err(CLEANUP.into());
        }
        Ok(Self {
            source,
            output,
            title,
            element,
            ends: ends.to_vec(),
            element_glue: l::generated_destruct::check(source.crate_, entry)?,
            panic: source.vectors.panic_in_cleanup.ok_or(CLEANUP)?,
        })
    }

    pub(super) fn edge(&self, row: Row<'_>, expected: &[l::Id]) -> Result<()> {
        self.cleanup(&kind(row)["Call"]["on_unwind"], expected)
    }

    pub(super) fn normal(&self, row: Row<'_>, local: l::Id, expected: &[l::Id]) -> Result<()> {
        let drop = &kind(row)["Drop"];
        self.drop(drop, local)?;
        self.cleanup(&drop["on_unwind"], expected)
    }

    fn cleanup(&self, block: &Value, expected: &[l::Id]) -> Result<()> {
        let statements = array(&block["statements"])?;
        if statements.len() != expected.len() + self.ends.len() + 1 {
            return Err(CLEANUP.into());
        }
        let (drops, rest) = statements.split_at(expected.len());
        self.ends(rest, "UnwindResume".into())?;
        for (statement, local) in drops.iter().zip(expected) {
            let drop = &statement["kind"]["Drop"];
            self.drop(drop, *local)?;
            self.ends(array(&drop["on_unwind"]["statements"])?, json!({
                "UnwindTerminate":["InCleanup",{
                    "id":self.panic,"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}
                }]
            }))?;
        }
        Ok(())
    }

    fn ends(&self, rows: &[Value], terminator: Value) -> Result<()> {
        let Some((last, markers)) = rows.split_last() else {
            return Err(CLEANUP.into());
        };
        if last["kind"] == terminator
            && markers.len() == self.ends.len()
            && markers
                .iter()
                .zip(&self.ends)
                .all(|(row, local)| row["kind"] == json!({"StorageDead":local}))
        {
            Ok(())
        } else {
            Err(CLEANUP.into())
        }
    }

    fn drop(&self, drop: &Value, local: l::Id) -> Result<()> {
        let place = &drop["place"];
        let target = &drop["fn_ptr"];
        let [region] = array(&target["generics"]["regions"])? else {
            return Err(CLEANUP.into());
        };
        if self.source.locals.get(&local) != Some(&&place["ty"])
            || place["kind"] != json!({"Local":local})
            || drop["kind"] != "Conditional"
            || !self.source.body_region(region)
        {
            return Err(CLEANUP.into());
        }
        let checked = if place["ty"] == *self.source.locals[&self.output] {
            let place: l::Place = serde_json::from_value(place.clone()).map_err(|_| CLEANUP)?;
            self.source
                .vectors
                .validate_drop_metadata(&place, target, &drop["kind"])?
        } else {
            let glue = if local == self.element {
                self.element_glue
            } else if let Some((_, glue)) = self.title.filter(|(id, _)| *id == local) {
                glue
            } else {
                return Err(CLEANUP.into());
            };
            target
                == &json!({"kind":{"Fun":glue},"generics":{
                    "regions":[region],"types":[],"const_generics":[],"trait_refs":[]
                }})
        };
        checked.then_some(()).ok_or_else(|| CLEANUP.into())
    }
}
