import Std

/-! A nested public name is resolved only at a unique LLBC declaration.
The inputs model the facts checked against the item index, file/span and
parsed Rust source. Correspondence of the Rust parser and the extraction to
these facts is outside this model. -/
namespace LlbcPublicRoots

structure Declaration where
  index : Nat
  name : String
  publicDecl : Bool
  exported : Bool
  indexed : Bool
  sourceMatches : Bool
  publicModule : Bool
  sameNameUse : Bool

def visible (d : Declaration) : Bool :=
  d.publicDecl && d.exported && d.indexed && d.sourceMatches &&
    (d.publicModule || d.sameNameUse)

def candidates (decls : List Declaration) (name : String) :=
  decls.filter fun d => d.name == name

def resolve (decls : List Declaration) (name : String) : Option Nat :=
  match candidates decls name with
  | [d] => if visible d then some d.index else none
  | _ => none

theorem authority (ds : List Declaration) (name : String) (i : Nat)
    (h : resolve ds name = some i) :
    ∃ d ∈ ds, d.index = i ∧ d.name = name ∧ d.publicDecl = true ∧
      d.exported = true ∧ d.indexed = true ∧ d.sourceMatches = true ∧
      (d.publicModule = true ∨ d.sameNameUse = true) ∧
      ∀ e ∈ ds, e.name = name → e = d := by
  unfold resolve at h
  split at h
  next d eq =>
    split at h
    next ok =>
      have member (e : Declaration) : e ∈ ds ∧ e.name = name ↔ e = d := by
        have : e ∈ candidates ds name ↔ e = d := by simp [eq]
        simpa [candidates] using this
      have facts := (member d).mpr rfl
      have v := ok
      simp [visible] at v
      exact ⟨d, facts.1, Option.some.inj h, facts.2, v.1.1.1.1, v.1.1.1.2,
        v.1.1.2, v.1.2, v.2, fun e mem n => (member e).mp ⟨mem, n⟩⟩
    next => contradiction
  next => contradiction

theorem hidden (ds : List Declaration) (d : Declaration)
    (mem : d ∈ ds) (h : d.publicModule = false) (r : d.sameNameUse = false) :
    resolve ds d.name = none := by
  cases eq : resolve ds d.name with
  | none => rfl
  | some i =>
    obtain ⟨e, _, _, _, _, _, _, _, vis, unique⟩ := authority ds d.name i eq
    have := unique d mem rfl
    subst e
    simp [h, r] at vis

theorem conflict (ds : List Declaration) (a b : Declaration)
    (ma : a ∈ ds) (mb : b ∈ ds) (same : b.name = a.name) (ne : a.index ≠ b.index) :
    resolve ds a.name = none := by
  cases eq : resolve ds a.name with
  | none => rfl
  | some i =>
    obtain ⟨d, _, _, _, _, _, _, _, _, unique⟩ := authority ds a.name i eq
    exact False.elim (ne (congrArg Declaration.index
      ((unique a ma rfl).trans (unique b mb same).symm)))

#print axioms authority
#print axioms hidden
#print axioms conflict
end LlbcPublicRoots
