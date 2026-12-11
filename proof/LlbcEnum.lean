/-!
The JavaScript layout of local Rust enums with payloads.

A value of variant `V` with fields `f₁ … fₙ` lowers to the object
`{ $tag: "V", f₁: v₁, …, fₙ: vₙ }`. Positional fields keep Charon's names
`_0`, `_1`, …. The emitter only admits variant and field names that are Rust
identifiers, and a Rust identifier never starts with `$`, so the tag key
cannot collide with a field.

The theorems below show that the lowering keeps everything a Rust `match`
can observe: the emitted `switch (x.$tag)` picks the arm Rust picks, each
field projection reads the payload Rust reads, and distinct Rust values
lower to distinct objects.
-/
namespace LlbcEnum

def tagKey : String := "$tag"

/-- What `identifier` in the emitter accepts as a first character. -/
def rustIdentStart (c : Char) : Bool := c == '_' || c.isAlpha

theorem tag_key_is_not_a_rust_identifier : rustIdentStart (tagKey.front) = false := by
  decide

structure Variant where
  name : String
  fields : List String

/-- The emitter refuses repeated field keys, and every key is a Rust identifier. -/
def Variant.WellFormed (variant : Variant) : Prop :=
  variant.fields.Nodup ∧ tagKey ∉ variant.fields

inductive Slot (α : Type) where
  | tag (name : String)
  | value (payload : α)

abbrev JsObject (α : Type) := List (String × Slot α)

/-- The object literal the emitter writes for a variant constructor. -/
def lower (variant : Variant) (payload : List α) : JsObject α :=
  (tagKey, .tag variant.name) :: variant.fields.zip (payload.map .value)

/-- `x.$tag` -/
def tagOf (object : JsObject α) : Option String :=
  match object.lookup tagKey with
  | some (.tag name) => some name
  | _ => none

/-- `x.key` for a payload field. -/
def field (object : JsObject α) (key : String) : Option α :=
  match object.lookup key with
  | some (.value payload) => some payload
  | _ => none

/-- `switch (x.$tag) { case "A": …; default: … }` -/
def select (arms : List (String × β)) (fallback : Option β) (object : JsObject α) : Option β :=
  match tagOf object with
  | none => none
  | some name =>
      match arms.lookup name with
      | some arm => some arm
      | none => fallback

/-- Rust's `match` on the variant at `index`, as LLBC states it: labelled arms
by variant index, then an optional fallback. -/
def rustSelect (arms : List (Nat × β)) (fallback : Option β) (index : Nat) : Option β :=
  match arms.lookup index with
  | some arm => some arm
  | none => fallback

/-- The emitter replaces each variant label by its name. -/
def labelArms (variants : List Variant) (arms : List (Nat × β)) : List (String × β) :=
  arms.filterMap fun (index, arm) => (variants[index]?).map fun variant => (variant.name, arm)

theorem tag_of_lower (variant : Variant) (payload : List α) :
    tagOf (lower variant payload) = some variant.name := by
  simp [tagOf, lower]

theorem lookup_zip_of_nodup {keys : List String} {values : List β} (nodup : keys.Nodup)
    (length : keys.length = values.length) (index : Nat) (bound : index < keys.length) :
    (keys.zip values).lookup keys[index] = values[index]? := by
  induction keys generalizing values index with
  | nil => simp at bound
  | cons key keys ih =>
      cases values with
      | nil => simp at length
      | cons value values =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at length
          have ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
          cases index with
          | zero => simp
          | succ index =>
              have bound : index < keys.length := by simpa using bound
              have different : keys[index] ≠ key := fun same => fresh (same ▸ List.getElem_mem bound)
              simp only [List.zip_cons_cons, List.lookup, List.getElem_cons_succ,
                List.getElem?_cons_succ]
              have : (keys[index] == key) = false := by simpa using different
              rw [this]
              exact ih rest length index bound

theorem field_of_lower (variant : Variant) (payload : List α) (wf : variant.WellFormed)
    (length : variant.fields.length = payload.length) (index : Nat)
    (bound : index < variant.fields.length) :
    field (lower variant payload) variant.fields[index] = payload[index]? := by
  have different : variant.fields[index] ≠ tagKey :=
    fun same => wf.2 (same ▸ List.getElem_mem bound)
  have skip : (variant.fields[index] == tagKey) = false := by simpa using different
  have found := lookup_zip_of_nodup wf.1 (by simpa using length) index bound
    (values := payload.map Slot.value)
  simp only [field, lower, List.lookup, skip, found, List.getElem?_map]
  cases payload[index]? <;> rfl

theorem zip_values_injective (keys : List String) (left right : List α)
    (leftLength : keys.length = left.length) (rightLength : keys.length = right.length)
    (same : keys.zip (left.map Slot.value) = keys.zip (right.map Slot.value)) :
    left = right := by
  induction keys generalizing left right with
  | nil =>
      cases left <;> cases right <;> simp_all
  | cons key keys ih =>
      cases left with
      | nil => simp at leftLength
      | cons x left =>
          cases right with
          | nil => simp at rightLength
          | cons y right =>
              simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq, Prod.mk.injEq,
                Slot.value.injEq, true_and] at same
              simp only [List.length_cons, Nat.add_right_cancel_iff] at leftLength rightLength
              rw [same.1, ih left right leftLength rightLength same.2]

theorem lower_injective (variant : Variant) (left right : List α)
    (leftLength : variant.fields.length = left.length)
    (rightLength : variant.fields.length = right.length)
    (same : lower variant left = lower variant right) : left = right := by
  simp only [lower, List.cons.injEq, true_and] at same
  exact zip_values_injective variant.fields left right leftLength rightLength same

theorem different_variants_stay_apart (first second : Variant) (left right : List α)
    (names : first.name ≠ second.name) : lower first left ≠ lower second right := by
  intro same
  have := congrArg tagOf same
  simp [tag_of_lower] at this
  exact names this

theorem lookup_label_arms (variants : List Variant) (names : (variants.map Variant.name).Nodup)
    (arms : List (Nat × β)) (valid : ∀ entry ∈ arms, entry.1 < variants.length)
    (index : Nat) (bound : index < variants.length) :
    (labelArms variants arms).lookup variants[index].name = arms.lookup index := by
  induction arms with
  | nil => rfl
  | cons entry arms ih =>
      obtain ⟨label, arm⟩ := entry
      have labelBound : label < variants.length := valid (label, arm) (by simp)
      have rest := ih (fun entry member => valid entry (by simp [member]))
      simp only [labelArms, List.filterMap_cons, List.getElem?_eq_getElem labelBound,
        Option.map_some] at rest ⊢
      by_cases equal : label = index
      · subst equal
        simp [List.lookup]
      · have distinct : variants[index].name ≠ variants[label].name := by
          intro same
          have := names.eq_of_getElem_eq (i := index) (j := label)
            (by simpa using bound) (by simpa using labelBound) (by simpa using same)
          exact equal this.symm
        have : (variants[index].name == variants[label].name) = false := by simpa using distinct
        have labels : (index == label) = false := by simpa using Ne.symm equal
        simp only [List.lookup, this, labels]
        exact rest

/-- The emitted switch agrees with Rust's match on every lowered value. -/
theorem lowering_preserves_match (variants : List Variant)
    (names : (variants.map Variant.name).Nodup)
    (arms : List (Nat × β)) (valid : ∀ entry ∈ arms, entry.1 < variants.length)
    (fallback : Option β) (index : Nat) (bound : index < variants.length) (payload : List α) :
    select (labelArms variants arms) fallback (lower variants[index] payload) =
      rustSelect arms fallback index := by
  simp only [select, tag_of_lower, rustSelect,
    lookup_label_arms variants names arms valid index bound]

def rustBindings : String :=
  "// Generated by proof/LlbcEnum.lean.\n" ++
  "pub const TAG_KEY: &str = \"" ++ tagKey ++ "\";\n"

end LlbcEnum

def main : IO Unit := IO.print LlbcEnum.rustBindings
