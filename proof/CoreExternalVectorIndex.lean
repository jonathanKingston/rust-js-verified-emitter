import Std

namespace CoreExternalVectorIndex

/- This ordering model leaves ordinary JavaScript relational comparisons
   abstract and separate. In particular the loop predicate need not be the
   complement of the bounds check. It assumes no coercion or array theorem. -/
def checkedRead (observeLength : α → Except ε β) (atOrAbove : ι → β → Bool)
    (readKey : α → ι → Except ε ρ) (panic : ε) (current : α) (index : ι) :
    Except ε ρ :=
  match observeLength current with
  | .error error => .error error
  | .ok length =>
    if atOrAbove index length then .error panic else readKey current index

def afterHeader (observeLength : α → Except ε β) (below atOrAbove : ι → β → Bool)
    (readKey : α → ι → Except ε ρ) (panic : ε)
    (header : α) (capture : Unit → Except ε α) (index : ι) : Except ε (Option ρ) :=
  match observeLength header with
  | .error error => .error error
  | .ok length =>
    if below index length then
      match capture () with
      | .error error => .error error
      | .ok current => (checkedRead observeLength atOrAbove readKey panic current index).map some
    else .ok none

theorem false_header_skips_recapture (header : α) (length : β)
    (atOrAbove : ι → β → Bool) (readKey : α → ι → Except ε ρ) (panic : ε)
    (capture : Unit → Except ε α) (index : ι) :
    afterHeader (fun _ => .ok length) (fun _ _ => false) atOrAbove readKey panic
      header capture index = .ok none := rfl

theorem current_bounds_precede_key (current : α) (length : β)
    (readKey : α → ι → Except ε ρ) (panic : ε) (index : ι) :
    checkedRead (fun _ => .ok length) (fun _ _ => true) readKey panic current index =
      .error panic := rfl

theorem approved_lookup_keeps_capture_and_exact_index (header current : α) (length : β)
    (readKey : α → ι → Except ε ρ) (panic : ε) (index : ι) :
    afterHeader (fun _ => .ok length) (fun _ _ => true) (fun _ _ => false) readKey panic
      header (fun _ => .ok current) index = (readKey current index).map some := rfl

theorem getter_error_precedes_bounds_and_key (current : α) (error panic : ε)
    (atOrAbove : ι → β → Bool) (readKey : α → ι → Except ε ρ) (index : ι) :
    checkedRead (fun _ => .error error) atOrAbove readKey panic current index =
      .error error := rfl

#print axioms false_header_skips_recapture
#print axioms current_bounds_precede_key
#print axioms approved_lookup_keeps_capture_and_exact_index
#print axioms getter_error_precedes_bounds_and_key

end CoreExternalVectorIndex
