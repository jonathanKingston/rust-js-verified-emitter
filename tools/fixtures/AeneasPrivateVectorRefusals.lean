import VectorEvidence

open Aeneas.Std AeneasScalar AeneasCallsArtifact

theorem wrong_vector_element_tag :
    decodePrivateVectorU32 (.vector .bool [.uint 7#u32]) = none := rfl

theorem wrong_scalar_width :
    decodePrivateVectorU32 (.vector .u32 [.byte 7#u8]) = none := rfl

theorem missing_nominal_field :
    decodePrivateVectorRecord1 (.vector (.record 1) [.record 1 [.uint 7#u32, .boolean false]]) = none := rfl

theorem wrong_nominal_element :
    decodePrivateVectorRecord1 (.vector (.record 1)
      [.record 0 [.uint 7#u32, .boolean false, .string "same shape"]]) = none := rfl

theorem bad_vector_refuses_at_callee :
    calls "PrivateVectorsSource.set_ready"
      [.record 0 [.vector .u32 [], .boolean false], .boolean true] = .fail .undef := rfl

#print axioms wrong_vector_element_tag
#print axioms wrong_scalar_width
#print axioms missing_nominal_field
#print axioms wrong_nominal_element
#print axioms bad_vector_refuses_at_callee
