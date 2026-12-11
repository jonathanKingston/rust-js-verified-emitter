import LengthEvidence
import CoreVectorLength

set_option Aeneas.customDoElab false

open Aeneas.Std AeneasScalar AeneasCallsArtifact

theorem length_observation_matches_core (element : VectorElement) (values : List Value)
    (fits : values.length ≤ Usize.max) :
    ∃ count : Usize,
      evalVectorLength element (.vector element values) = some (.usize count) ∧
      count.val = CoreVectorLength.length values := by
  let count := alloc.vec.Vec.len (alloc.vec.Vec.from values fits)
  exact ⟨count, by simp [evalVectorLength, fits, count], by simp [count, CoreVectorLength.length]⟩

theorem length_can_exceed_u32 (element : VectorElement) (values : List Value)
    (wide : U32.max < values.length) (fits : values.length ≤ Usize.max) :
    ∃ count : Usize,
      evalVectorLength element (.vector element values) = some (.usize count) ∧ U32.max < count.val := by
  obtain ⟨count, eval, exactLength⟩ := length_observation_matches_core element values fits
  exact ⟨count, eval, by simpa [exactLength, CoreVectorLength.length] using wide⟩

theorem length_overwide_refused (element : VectorElement) (values : List Value)
    (wide : Usize.max < values.length) :
    evalVectorLength element (.vector element values) = none :=
  evalVectorLength_refuses_width element values wide

theorem empty_length_is_zero :
    evalVectorLength .u32 (.vector .u32 []) = some (.usize 0#usize) := by
  simp [evalVectorLength, Usize.ofNatCore]

theorem two_elements_are_counted :
    evalVectorLength .u32 (.vector .u32 [.uint 4#u32, .uint 7#u32]) = some (.usize 2#usize) := by
  have fits : 2 ≤ Usize.max := by scalar_tac
  simp [evalVectorLength, fits, Usize.ofNatCore]

theorem nonvector_witness_refused :
    evalVectorLength .u32 (.uint 0#u32) = none := rfl

theorem wrong_element_tag_refused :
    evalVectorLength .u32 (.vector .u8 []) = none := rfl

theorem malformed_record_vector_refused :
    calls "LengthSource.above" [.record 0 [.vector (.record 1) [.record 1 []]], .uint 0#u32] =
      .fail .undef := rfl

#print axioms length_observation_matches_core
#print axioms length_can_exceed_u32
#print axioms length_overwide_refused
#print axioms empty_length_is_zero
#print axioms two_elements_are_counted
#print axioms nonvector_witness_refused
#print axioms wrong_element_tag_refused
#print axioms malformed_record_vector_refused
